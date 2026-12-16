"""Check the pinned OAI proof with targeted Mathlib imports on limited RAM.

Run from the repository root with Python 3. The package checkout stays intact.
The only source transformation replaces complete 'import Mathlib' lines.
"""

import os
import re
import subprocess
import tempfile
from pathlib import Path

OAI = Path(".lake/packages/OAI").resolve()
MAIN = "OAI.NumberTheory.ExtendedRiemannHypothesis.Main"
CHECK = Path("scripts/verify_erdos385_grid_rh.lean")
IMPORT = re.compile(r"^(?:(?:public|meta) )*import (?:all )?([\w.]+)", re.MULTILINE)

COMMON = (
    "Mathlib.MeasureTheory.Constructions.HaarToSphere",
    "Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace",
    "Mathlib.Analysis.InnerProductSpace.Projection.Reflection",
    "Mathlib.Analysis.Normed.Module.Normalize",
    "Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional",
    "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.Ring",
    "Mathlib.Tactic.FieldSimp",
    "Mathlib.Tactic.Positivity",
    "Mathlib.Tactic.FunProp",
    "Mathlib.Tactic.GCongr",
)
PROBABILITY = (
    "Mathlib.Probability.Distributions.Gaussian.Multivariate",
    "Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence",
    "Mathlib.Probability.Distributions.Gaussian.Fernique",
    "Mathlib.Probability.Distributions.Poisson.Basic",
    "Mathlib.Probability.Moments.MGFAnalytic",
    "Mathlib.Probability.Distributions.Gamma",
    "Mathlib.MeasureTheory.Constructions.UnitInterval",
    "Mathlib.Analysis.Matrix.Order",
    "Mathlib.Analysis.SpecialFunctions.Gamma.Beta",
    "Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform",
    "Mathlib.Analysis.SpecialFunctions.Integrals.Log",
    "Mathlib.MeasureTheory.Integral.DominatedConvergence",
    "Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym",
)
EXTRA = {
    "OAI.Probability.Perceptron.Cascade.PoissonLaplace": (
        "Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp",
        "Mathlib.Probability.ProductMeasure",
    ),
    "OAI.Probability.Perceptron.Cascade.StableCascade": (
        "Mathlib.MeasureTheory.Category.MeasCat",
        "Mathlib.MeasureTheory.Integral.Gamma",
    ),
    "OAI.Probability.Perceptron.Control.ControlDrift": (
        "Mathlib.Probability.BrownianMotion.Basic",
    ),
    "OAI.Probability.Perceptron.Interpolation.FiniteOverlap": (
        "Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp",
    ),
    "OAI.Probability.Perceptron.Pressure.FiniteTerminal": (
        "Mathlib.Topology.ContinuousMap.BoundedCompactlySupported",
        "Mathlib.Analysis.Calculus.BumpFunction.InnerProduct",
        "Mathlib.Geometry.Manifold.SmoothApprox",
    ),
    "OAI.Probability.Perceptron.Pressure.TerminalVariational": (
        "Mathlib.Probability.Independence.BoundedContinuousFunction",
        "Mathlib.MeasureTheory.Order.Group.Lattice",
    ),
    "OAI.Probability.Perceptron.Sphere.SphereBridge": (
        "Mathlib.MeasureTheory.Function.SpecialFunctions.Inner",
    ),
    "OAI.Probability.Perceptron.Variational.CovarianceMatrix": (
        "Mathlib.MeasureTheory.Measure.LevyConvergence",
        "Mathlib.MeasureTheory.Measure.Portmanteau",
        "Mathlib.MeasureTheory.Function.Floor",
        "Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd",
    ),
    "OAI.Probability.Perceptron.Variational.NormSquareBand": (
        "Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp",
    ),
    "OAI.Probability.Perceptron.Variational.StableMassKernel": (
        "Mathlib.Probability.Kernel.WithDensity",
    ),
}


def module_path(module):
    return Path(*module.split("."))


def adjust(module, source):
    names = COMMON
    if module.startswith("OAI.Probability.Perceptron."):
        names += PROBABILITY
    names += EXTRA.get(module, ())
    replacement = "".join(f"import {name}\n" for name in names)
    return re.sub(r"^import Mathlib\n", replacement, source, flags=re.MULTILINE)


def plan():
    """Return the stock build targets and affected modules in import order."""
    seen = set()
    changed = {}
    targets = set()

    def visit(module):
        if not module.startswith("OAI.") or module in seen:
            return
        seen.add(module)
        source = (OAI / module_path(module).with_suffix(".lean")).read_text()
        imports = IMPORT.findall(source)
        for dep in imports:
            visit(dep)
        if "Mathlib" in imports or any(dep in changed for dep in imports):
            updated = adjust(module, source)
            changed[module] = updated
            targets.update(name for name in IMPORT.findall(updated) if name not in changed)

    visit(MAIN)
    targets.update(name for name in IMPORT.findall(CHECK.read_text()) if name not in changed)
    if MAIN not in changed or "Mathlib" in targets:
        raise RuntimeError("Unexpected OAI import graph. Check the pinned revision.")
    return targets, changed


def compile_overlay(folder, changes):
    # Lean resolves an entire top-level namespace from its first search path.
    # Link the stock dependencies while keeping all affected outputs separate.
    stock = OAI / ".lake/build/lib/lean"
    for obj in stock.glob("OAI/**/*"):
        if not obj.is_file():
            continue
        path = obj.relative_to(stock)
        if ".".join((*path.parent.parts, path.name.split(".")[0])) in changes:
            continue
        link = folder / path
        link.parent.mkdir(parents=True, exist_ok=True)
        link.symlink_to(obj)

    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    env = dict(os.environ, LEAN_PATH=str(folder) + os.pathsep + lean_path)
    for name, body in changes.items():
        print(f"Checking {name}", flush=True)
        src = folder / module_path(name).with_suffix(".lean")
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(body)
        subprocess.run(
            ["lean", "-DautoImplicit=false", "-R", folder, "-o", src.with_suffix(".olean"), src],
            env=env, check=True,
        )
    subprocess.run(["lean", "-DwarningAsError=true", CHECK], env=env, check=True)


def main():
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    targets, changes = plan()
    subprocess.run(["lake", "build", *("+" + name for name in sorted(targets))], check=True)
    scratch = Path.home() / ".cache/task-tmp"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="erdos385-rh.") as tmp:
        compile_overlay(Path(tmp), changes)


if __name__ == "__main__":
    main()
