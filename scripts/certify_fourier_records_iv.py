"""Exact Sturm Global Root Isolation + Self-Certified Symbolic Antiderivatives + 120-Digit Directed-Rounding
mpmath.iv Fourier Witness Certification for ALL Pure-mpmath.iv Certified Brun-Titchmarsh Records:
  1. A = 1493/500 = 2.986  (Depth-4 ONLY pure mpmath.iv record, D=40)
  2. A = 597/200  = 2.985  (Depth-3+4 pure mpmath.iv record, D=40)
  3. A = 593/200  = 2.965  (Depth-3+4+5+6 pure mpmath.iv WORLD RECORD, D=32 & D=40 -> breaks < 0.82398!)
Plus pure mpmath.iv dual upper bound certification for A = 593/200 = 2.965.

Run:
    python3 scripts/certify_fourier_records_iv.py [--write]
"""
import argparse
import json
from multiprocessing import cpu_count
from pathlib import Path
import sys
import time
import mpmath as mp
from mpmath import iv

SCRIPT_DIR = Path(__file__).resolve().parent
DATA_DIR = SCRIPT_DIR / "data"
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from certify_rigorous_iv import verify_iv_erf, certify_witness, fmt_lo, fmt_hi, iv_lo, iv_hi
from certify_dual_iv import certify_dual_iv_case


def main():
    parser = argparse.ArgumentParser(
        description="Sturm + 120-dps mpmath.iv Fourier primal & dual certifier for Depth 3-6 BT records."
    )
    parser.add_argument(
        "--write",
        action="store_true",
        help="Write certified output JSON files into scripts/data/",
    )
    args = parser.parse_args()

    t0 = time.time()

    # Step 1: Verify consistency of Depth 3+4 and Depth 5+6 pure mpmath.iv JSON certificates.
    with open(DATA_DIR / "depth4_iv_cert.json") as f:
        d34 = json.load(f)
    with open(DATA_DIR / "depth56_iv_cert.json") as f:
        d56 = json.load(f)
    with open(DATA_DIR / "fourier_world_record_certs.json") as f:
        stored_certs = json.load(f)

    # Recompute exact directed-rounding sum of Depth 3 + Depth 4 + Depth 5 + Depth 6.
    iv.dps = 40
    mp.mp.dps = 60
    d3 = iv.mpf(d34["components_lo"]["Depth3_odd_boost"])
    d4 = iv.mpf(d34["Delta_B4_lo"])
    d5 = iv.mpf(d56["depth5_lo"])
    d6 = iv.mpf(d56["depth6_lo"])
    tot_36 = d3 + d4 + d5 + d6
    B_36_ub = iv.mpf(3) - tot_36
    print(f"[CHECK] Depth-4 ONLY B <= {fmt_hi(iv_hi(iv.mpf(3) - d4), 14)}  (< 1493/500 = 2.986)")
    print(f"[CHECK] Depth-3+4    B <= {fmt_hi(iv_hi(iv.mpf(3) - d3 - d4), 14)}  (< 597/200 = 2.985)")
    print(f"[CHECK] Depth-3..6   B <= {fmt_hi(iv_hi(B_36_ub), 14)}  (< 593/200 = 2.965)")
    assert iv_hi(iv.mpf(3) - d4) < mp.mpf("2.986")
    assert iv_hi(iv.mpf(3) - d3 - d4) < mp.mpf("2.985")
    assert iv_hi(B_36_ub) < mp.mpf("2.965"), f"B_36_ub = {iv_hi(B_36_ub)} not < 2.965!"

    # Step 2: Restore 120-digit mpmath.iv precision for exact Sturm + 120-digit Fourier certificates.
    iv.dps = 120
    mp.mp.dps = 140
    verify_iv_erf()

    target_names = [
        "depth4_A_1493_500_D40",
        "depth34_A_597_200_D40",
        "depth3456_A_593_200_D32",
        "depth3456_A_593_200_D40",
    ]

    certs = {
        "bt_iv_summary": {
            "B4_ub": fmt_hi(iv_hi(iv.mpf(3) - d4), 15),
            "B34_ub": fmt_hi(iv_hi(iv.mpf(3) - d3 - d4), 15),
            "B3456_ub": fmt_hi(iv_hi(B_36_ub), 15),
        },
        "witnesses": {},
        "certificates": {},
    }

    for name in target_names:
        w = stored_certs["witnesses"][name]
        certs["witnesses"][name] = w
        certs["certificates"][name] = certify_witness(
            name, w["A_num"], w["A_den"], w["c_str"], do_quad_crosscheck=(w["D"] <= 32)
        )

    # Assert headline world record < 0.82398 (< 0.8240).
    rec_invC = mp.mpf(certs["certificates"]["depth3456_A_593_200_D40"]["invC_upper_bound_20"])
    assert rec_invC < mp.mpf("0.82398"), f"Expected < 0.82398, got {rec_invC}"
    print(
        f"\n>>> CONFIRMED 100% PURE mpmath.iv WORLD RECORD: "
        f"1/C^+(593/200) <= {certs['certificates']['depth3456_A_593_200_D40']['invC_upper_bound_20']} < 0.82398!"
    )

    # Step 3: Pure mpmath.iv dual upper bound for A = 593/200 = 2.965.
    print("\n>>> Certifying pure mpmath.iv dual upper bound for A = 593/200 = 2.965...", flush=True)
    dual_2965 = certify_dual_iv_case("593_200", 593, 200, n_workers=min(cpu_count(), 16))
    certs["dual_593_200"] = dual_2965

    if args.write:
        d56["depth3_lo"] = d34["components_lo"]["Depth3_odd_boost"]
        d56["depth4_lo"] = d34["Delta_B4_lo"]
        d56["Delta_B_total_lo"] = fmt_lo(iv_lo(tot_36), 15)
        d56["B_total_ub"] = fmt_hi(iv_hi(B_36_ub), 15)
        with open(DATA_DIR / "depth56_iv_cert.json", "w") as f:
            json.dump(d56, f, indent=2)

        with open(DATA_DIR / "dual_iv_certificates.json") as f:
            duals = json.load(f)
        duals["593_200"] = dual_2965
        with open(DATA_DIR / "dual_iv_certificates.json", "w") as f:
            json.dump(duals, f, indent=2)

        with open(DATA_DIR / "fourier_world_record_certs.json", "w") as f:
            json.dump(certs, f, indent=2)
        print(f"\nALL FOURIER & DUAL CERTIFICATES PASSED AND SAVED ({time.time()-t0:.1f}s)!")
    else:
        print(
            f"\nALL FOURIER & DUAL CERTIFICATES PASSED ({time.time()-t0:.1f}s) "
            f"(read-only verify mode; pass --write to update scripts/data/*.json)!"
        )


if __name__ == "__main__":
    main()
