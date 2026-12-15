#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cfenv>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iomanip>
#include <iostream>
#include <string>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <utility>
#include <vector>

#if defined(__FAST_MATH__)
#error This checker requires IEEE-754 arithmetic without fast-math.
#endif
#pragma STDC FP_CONTRACT OFF

namespace {

using Real = double;
using Slope = unsigned __int128;
using Box = std::pair<Real, Real>;
using Factors = std::vector<Box>;

constexpr Real inf = std::numeric_limits<Real>::infinity();
constexpr Real quarter = 0.25;
constexpr Real half = 0.5;
constexpr Real boundary_margin = 0x1p-17;
constexpr Real level_margin = 0x1p-14;
constexpr Real tiny_edge = 0x1.47ae147ae147bp-8;  // Upper neighbor of 1/200.
constexpr int max_power = 80;
constexpr Slope slope_scale = (Slope{3516486066613672ULL} << 64) + 305272273995966848ULL;

// For finite nonzero binary64 values, integer adjacency is exactly nextafter.
template <bool Up>
Real neighbor(Real x) {
    auto bits = std::bit_cast<std::uint64_t>(x);
    auto magnitude = bits & 0x7fffffffffffffffULL;
    if (magnitude == 0 || magnitude >= 0x7ff0000000000000ULL)
        return std::nextafter(x,Up ? inf : -inf);
    bool positive = (bits >> 63) == 0;
    return std::bit_cast<Real>(Up == positive ? bits+1 : bits-1);
}

Real down(Real x) { return neighbor<false>(x); }
Real up(Real x) { return neighbor<true>(x); }
Real add_lo(Real a, Real b) { return a == 0 ? b : b == 0 ? a : down(a+b); }
Real add_hi(Real a, Real b) { return a == 0 ? b : b == 0 ? a : up(a+b); }
Real sub_lo(Real a, Real b) { return a == b ? 0 : down(a-b); }
Real sub_hi(Real a, Real b) { return a == b ? 0 : up(a-b); }
Real mul_lo(Real a, Real b) { return a == 0 || b == 0 ? 0 : down(a*b); }
Real mul_hi(Real a, Real b) { return a == 0 || b == 0 ? 0 : up(a*b); }
Real div_lo(Real a, Real b) { return a == 0 ? 0 : down(a/b); }
Real div_hi(Real a, Real b) { return a == 0 ? 0 : up(a/b); }

Box add(Box a, Box b) {
    return {add_lo(a.first,b.first),add_hi(a.second,b.second)};
}

Box sum(const Factors& factors) {
    Box result{0,0};
    for (Box b : factors) result = add(result,b);
    return result;
}

Box residual(Box used) {
    return {std::max(0.,sub_lo(1,used.second)),std::max(0.,sub_hi(1,used.first))};
}

// x is in [1,2], so v=(x-1)/(x+1) is in [0,1/3]. Bound the
// 12-term positive atanh series and its geometric tail independently of libm.
Real log_lo(Real x) {
    Real v = div_lo(sub_lo(x,1),add_hi(x,1));
    Real v2 = mul_lo(v,v);
    Real power = v;
    Real result = 0;
    for (int j = 1; j <= 23; j += 2) {
        result = add_lo(result,div_lo(power,j));
        power = mul_lo(power,v2);
    }
    return mul_lo(2,result);
}

Real log_hi(Real x) {
    Real v = div_hi(sub_hi(x,1),add_lo(x,1));
    Real v2 = mul_hi(v,v);
    Real power = v;
    Real result = 0;
    for (int j = 1; j <= 23; j += 2) {
        result = add_hi(result,div_hi(power,j));
        power = mul_hi(power,v2);
    }
    return mul_hi(2,add_hi(result,div_hi(power,mul_lo(25,sub_lo(1,v2)))));
}

Real harmonic_mass(Box b) {
    if (b.first == b.second) return 0;
    Real ratio = div_hi(b.second,b.first);
    if (ratio <= 2) return log_hi(ratio);
    return div_hi(sub_hi(b.second,b.first),b.first);
}

bool unit_possible(Box used) { return used.first <= 1 && used.second >= 1; }

Real upper_buchstab(Real a, Real b) {
    if (b < 1) return 0;
    Real answer = a <= 2 ? div_hi(1,std::max(a,1.)) : 0.;
    if (b >= 2.75) return std::max(answer,div_hi(71,125));
    if (b >= 2) {
        Real numerator = add_hi(1,log_hi(sub_hi(b,1)));
        answer = std::max(answer,div_hi(numerator,b));
    }
    return answer;
}

Real full_loss(const Factors& factors, Box used) {
    Box last = factors.back();
    Box rem = residual(used);
    Real loss = 0;
    if (rem.second >= last.first) {
        Real a = div_lo(rem.first,last.second);
        Real b = div_hi(rem.second,last.first);
        Real density = upper_buchstab(a,b);
        Real width = sub_hi(last.second,last.first);
        Real inverse_mass = div_hi(width,mul_lo(last.first,last.second));
        loss = mul_hi(density,inverse_mass);
        for (std::size_t i = 0; i+1 < factors.size(); ++i)
            loss = mul_hi(loss,harmonic_mass(factors[i]));
    }
    if (unit_possible(used)) {
        // Fix all coordinates except the last prime. The projection bounds its
        // normalized long-interval density even when the box touches the simplex.
        Real unit = div_hi(1,last.first);
        for (std::size_t i = 0; i+1 < factors.size(); ++i) {
            Box other{0,0};
            for (std::size_t j = 0; j < factors.size(); ++j)
                if (i != j) other = add(other,factors[j]);
            Box allowed = residual(other);
            Box projection{std::max(factors[i].first,allowed.first),
                           std::min(factors[i].second,allowed.second)};
            if (projection.first > projection.second) return loss;
            unit = mul_hi(unit,harmonic_mass(projection));
        }
        loss = add_hi(loss,unit);
    }
    return loss;
}

// Adjacent pieces share their stored endpoints. The final piece always ends
// at hi, including when a floating-point increment is just short of hi.
template <class Check>
bool cover(Real lo, Real hi, Real step, const Check& check) {
    if (lo > hi) return true;
    if (lo == hi) return check(lo,hi);
    while (lo < hi) {
        Real next = std::min(hi,lo+step);
        if (next <= lo || !check(lo,next)) return false;
        lo = next;
    }
    return true;
}

template <class Check>
bool bisect_cover(Real lo, Real hi, Real step, Real minimum, const Check& check) {
    auto cell = [&](auto&& recurse, Real a, Real b) -> bool {
        if (check(a,b)) return true;
        if (b-a <= minimum) return false;
        Real mid = std::midpoint(a,b);
        return recurse(recurse,a,mid) && recurse(recurse,mid,b);
    };
    return cover(lo,hi,step,[&](Real a, Real b){ return cell(cell,a,b); });
}

struct Values {
    Real w;
    Real u;
};

Values operator+(Values a, Values b) {
    return {add_lo(a.w,b.w),add_lo(a.u,b.u)};
}

Values best_of(Values a, Values b) {
    return {std::max(a.w,b.w),std::max(a.u,b.u)};
}

Values worst_of(Values a, Values b) {
    return {std::min(a.w,b.w),std::min(a.u,b.u)};
}

// All affine numerators and products used below have absolute value < 512.
// Each evaluated result uses at most 12 rounded operations and rational
// coefficients, with divisors >= 1. The error in either result is < 2^-40
// (see the arithmetic bounds in the paper). DP sums are rounded individually.
Values affine_lower(Real w, Real u) {
    return {sub_lo(w,0x1p-40),sub_lo(u,0x1p-40)};
}

Values power_bounds(int k, Box a, Real t) {
    auto [lo,hi] = a;
    Real kl = k*lo;
    Real kh = k*hi;
    Real dt = t-half;
    Values diagonal{t/(2*k), t/k-hi};
    Values mvt{(dt+kl)/(2*k), dt/k};
    Values huxley{(dt+2*kl)/(6*k), dt/(3*k)-hi/3};
    Values jutila = worst_of({(3*dt+6*kl)/(16*k),3*dt/(8*k)-hi/4},
                             {(dt+6*kl)/(24*k),dt/(12*k)-hi/2});
    Values gm_last{(dt+1.6*kl)/(4*k),dt/(2*k)-hi/5};
    Values gm = worst_of({(t+0.4*kl)/(4*k),t/(2*k)-0.8*hi},gm_last);
    Values off = best_of(best_of(mvt,huxley),best_of(jutila,gm));
    if (mul_lo(k,lo) > add_hi(div_hi(1,3),boundary_margin)) {
        Values cgl = worst_of({(t-quarter+kl)/(4*k),(t-quarter)/(2*k)-hi/2},gm_last);
        off = best_of(off,cgl);
    }
    if (mul_lo(k,lo) > add_hi(div_hi(5,12),boundary_margin) &&
        mul_hi(k,hi) < sub_lo(half,boundary_margin)) {
        Real n = std::min(0.3,7./30+(t-0.2)/(12*(t >= 0.2 ? kh : kl)-3));
        Values third{lo*n,t >= 0.2 ? hi*(2*n-1) : 2*lo*n-hi};
        off = best_of(off,worst_of({(t-quarter+kl)/(4*k),(t-quarter)/(2*k)-hi/2},third));
    }
    Values lower = worst_of(diagonal,off);
    return affine_lower(lower.w,lower.u);
}

Values nonzeta(Box a, Real t) {
    Values best{0,-a.second};
    if (a.first <= 0) return best;
    int limit = static_cast<int>(std::min(10.,std::ceil(1/a.first)));
    for (int k = 1; k <= limit; ++k) {
        best = best_of(best,power_bounds(k,a,t));
        // At this power mean value already gives the diagonal everywhere.
        // Every larger power has a weaker diagonal bound.
        if (mul_lo(k,a.first) > add_hi(half,boundary_margin)) return best;
    }
    if (a.first < 0.1) {
        for (Real candidate : {std::floor(0.35/a.second),std::floor(0.42/a.second),
             std::floor(0.5/a.second),std::ceil(0.5/a.first),std::floor(0.7/a.second)}) {
            if (candidate > limit && candidate <= max_power)
                best = best_of(best,power_bounds(static_cast<int>(candidate),a,t));
        }
    }
    best.u = std::max(best.u,sub_lo(mul_lo(2,best.w),a.second));
    return best;
}

Values zeta(Box z, Real t) {
    Values bound = affine_lower(std::max({(t-half)/4+z.first/2,(t-1)/12+z.first/2,
                                         z.first/2-13./168}),
                                std::max({(t-half)/2,(t-1)/6,-13./84}));
    return best_of(bound,{0,-z.second});
}

std::array<Box,64> subset_lengths(const Factors& f) {
    std::array<Box,64> lengths{};
    for (int mask = 1; mask < (1 << f.size()); ++mask) {
        int first = mask & -mask;
        int i = std::countr_zero(static_cast<unsigned>(first));
        lengths[mask] = add(lengths[mask^first],f[i]);
    }
    return lengths;
}

template <class Value, class Join, class Best>
void partition_max(int full, const Value* atom, Value* optimum, Join join, Best best) {
    optimum[0] = {};
    for (int mask = 1; mask <= full; ++mask) {
        optimum[mask] = atom[mask];
        int first = mask & -mask;
        for (int sub = (mask-1)&mask; sub; sub = (sub-1)&mask)
            if (sub & first) optimum[mask] = best(optimum[mask],join(atom[sub],optimum[mask^sub]));
    }
}

struct LevelTest {
    Real rho;
    int full;
    Box z;
    std::array<Box,64> length;

    Real lower(Real t) const {
        Values item[64], dp[64];
        for (int mask = 1; mask <= full; ++mask) item[mask] = nonzeta(length[mask],t);
        partition_max(full,item,dp,[](Values a, Values b){ return a+b; },best_of);
        Values zbound = z.second > 0 ? zeta(z,t) : Values{0,0};
        Real best = (zbound+dp[full]).w;
        for (int b = 1; b <= full; ++b) {
            int c = full^b;
            Values v = zbound+dp[c];
            v.u = std::max(v.u,sub_lo(mul_lo(2,v.w),add_hi(z.second,length[c].second)));
            Real paired = std::min(mul_lo(2,v.w),add_lo(add_lo(half,rho),v.u));
            best = std::max(best,paired);
        }
        return best;
    }

    bool tiny() const {
        Slope atom[64], dp[64];
        for (int i = 1; i <= full; ++i) {
            atom[i] = 0;
            Real lo = length[i].first;
            if (lo <= 0) continue;
            Real estimate = std::floor((quarter+tiny_edge+boundary_margin)/lo);
            if (estimate > max_power) continue;
            int k = std::max(1,static_cast<int>(estimate));
            for (; k <= max_power; ++k)
                if (mul_lo(k,lo) > add_hi(add_hi(quarter,tiny_edge),boundary_margin)) break;
            if (k <= max_power) atom[i] = slope_scale/(2*k);
        }
        partition_max(full,atom,dp,[](Slope a,Slope b){return a+b;},
                      [](Slope a,Slope b){return std::max(a,b);});
        Slope zs = z.second > 0 ? slope_scale/4 : 0;
        if (zs+dp[full] > slope_scale || (zs && zs+dp[full] == slope_scale)) return true;
        auto saves = [&](int mask, Slope target) {
            if (zs+dp[mask] > target || (zs && zs+dp[mask] == target)) return true;
            for (int unused = (mask-1)&mask; unused; unused = (unused-1)&mask)
                if (length[unused].first > 0 && zs+dp[mask^unused] >= target)
                    return true;
            return false;
        };
        if (full > 0 && saves(full,slope_scale)) return true;
        for (int b = 1; b <= full; ++b) {
            if (length[b].first > add_hi(sub_hi(half,rho),boundary_margin) &&
                saves(full^b,slope_scale/2)) return true;
        }
        return false;
    }

    bool covers(Real lo, Real hi, Real value, int depth = 0) const {
        if (value > add_hi(hi,level_margin)) return true;
        if (value <= add_hi(lo,level_margin) || depth == 8) return false;
        Real mid = std::midpoint(lo,hi);
        return covers(lo,mid,value,depth+1) && covers(mid,hi,lower(mid),depth+1);
    }
};

constexpr int table_size = 250;
using IndexBox = std::array<int,3>;

struct Counts {
    Real loss = 0;
    std::uint64_t root_guards = 0;
    std::uint64_t even_guards = 0;
    std::uint64_t odd_guards = 0;
};

class Sieve {
public:
    explicit Sieve(int rho_thousandths, int sub_grid)
        : rho(div_lo(rho_thousandths,1000)), sub_step(1./sub_grid),
          table(3*(table_size+1)*(table_size+1)),
          missing(3*(table_size+1)*(table_size+2)) {
        std::vector<Real> grid{tiny_edge};
        cover(tiny_edge,0.05,0.003,[&](Real,Real b){ grid.push_back(b); return true; });
        cover(0.05,half,0.01,[&](Real,Real b){ grid.push_back(b); return true; });
        for (std::size_t i = 1; i < grid.size(); ++i) times.push_back({grid[i-1],grid[i]});
        std::stable_sort(times.begin(),times.end(),[](Box a,Box b){
            return std::abs(a.first-0.30) < std::abs(b.first-0.30);
        });
    }

    void build_table(unsigned threads) {
        std::vector<IndexBox> work;
        for (int total = table_size-2; total <= table_size; ++total)
            for (int i = 0; i <= total; ++i)
                for (int j = 0; j <= std::min(i,total-i); ++j) {
                    int k = total-i-j;
                    if (k <= j) work.push_back({k,j,i});
                }
        parallel(work.size(),threads,[&](std::size_t at) {
            IndexBox cell = work[at];
            Factors f;
            for (int i : cell) f.push_back({div_lo(i,table_size),div_hi(i+1,table_size)});
            if (levels(f)) {
                do { table[index(cell)] = true; }
                while (std::next_permutation(cell.begin(),cell.end()));
            }
        });
        for (int layer = 0; layer < 3; ++layer)
            for (int i = 0; i <= table_size; ++i) {
                int row = (layer*(table_size+1)+i)*(table_size+2);
                for (int j = 0; j <= table_size; ++j) {
                    int total = table_size-2+layer;
                    missing[row+j+1] = missing[row+j]+!table[index({i,j,total-i-j})];
                }
            }
    }

    std::vector<Box> outer_bands(int grid) const {
        std::vector<Box> bands;
        if (!cover(rho,half,1./grid,[&](Real lo,Real hi) {
            bands.push_back({lo,hi});
            return true;
        }) || bands.front().first != rho || bands.back().second != half)
            throw std::runtime_error("outer grid does not cover its domain");
        return bands;
    }

    // One root cell: the larger prime in band i, the smaller in band j <= i.
    Counts root_cell(const std::vector<Box>& bands, std::size_t i, std::size_t j) const {
        Counts cell;
        cell.loss = even_loss({bands[i],bands[j]},1,cell,true);
        return cell;
    }

    // With a certificate file, every root cell is written in the order of
    // summation: "i j a_lo a_hi b_lo b_hi loss root even odd", reals in %a.
    Counts run(int grid, unsigned threads, std::FILE* certificate = nullptr) const {
        std::vector<Box> bands = outer_bands(grid);
        std::vector<Counts> rows(bands.size());
        std::vector<std::vector<Counts>> cells(bands.size());
        parallel(bands.size(),threads,[&](std::size_t i) {
            Counts& row = rows[i];
            cells[i].resize(i+1);
            for (std::size_t j = 0; j <= i; ++j) {
                Counts cell = root_cell(bands,i,j);
                cells[i][j] = cell;
                row.loss = add_hi(row.loss,cell.loss);
                row.root_guards += cell.root_guards;
                row.even_guards += cell.even_guards;
                row.odd_guards += cell.odd_guards;
            }
            if ((i+1) % 50 == 0)
                std::fprintf(stderr,"completed outer row %zu/%zu\n",i+1,bands.size());
        });
        if (certificate)
            for (std::size_t i = 0; i < bands.size(); ++i)
                for (std::size_t j = 0; j <= i; ++j) {
                    const Counts& c = cells[i][j];
                    std::fprintf(certificate,"%zu %zu %a %a %a %a %a %llu %llu %llu\n",i,j,
                                 bands[i].first,bands[i].second,bands[j].first,bands[j].second,
                                 c.loss,static_cast<unsigned long long>(c.root_guards),
                                 static_cast<unsigned long long>(c.even_guards),
                                 static_cast<unsigned long long>(c.odd_guards));
                }
        Counts total;
        for (Counts row : rows) {
            total.loss = add_hi(total.loss,row.loss);
            total.root_guards += row.root_guards;
            total.even_guards += row.even_guards;
            total.odd_guards += row.odd_guards;
        }
        return total;
    }

private:
    Real rho;
    Real sub_step;
    std::vector<unsigned char> table;
    std::vector<int> missing;
    std::vector<Box> times;

    static std::size_t index(IndexBox cell) {
        int layer = cell[0]+cell[1]+cell[2]-(table_size-2);
        return (layer*(table_size+1)+cell[0])*(table_size+1)+cell[1];
    }

    template <class Work>
    static void parallel(std::size_t size, unsigned threads, Work work) {
        std::atomic<std::size_t> next{0};
        std::vector<std::jthread> workers;
        for (unsigned i = 0; i < threads; ++i)
            workers.emplace_back([&]{
                for (std::size_t j = next++; j < size; j = next++) work(j);
            });
    }

    bool two_long(Real a, Real b) const {
        return std::min(a,b) > add_hi(sub_hi(half,rho),boundary_margin);
    }

    bool levels(const Factors& factors, Box z = {0,0}) const {
        if (factors.size() > 6) return false;
        auto lengths = subset_lengths(factors);
        int full = (1 << factors.size())-1;
        Box combined = add(lengths[full],z);
        if (!unit_possible(combined)) return true;
        auto original = lengths;
        for (int mask = 1; mask <= full; ++mask) {
            Box c = residual(add(z,original[full^mask]));
            lengths[mask] = {std::max(original[mask].first,c.first),
                             std::min(original[mask].second,c.second)};
            if (lengths[mask].first > lengths[mask].second) return true;
        }
        if (z.second == 0) {
            for (int a = 1; a < full; ++a) {
                int rest = full^a;
                for (int b = (rest-1)&rest; b; b = (b-1)&rest)
                    if (lengths[rest^b].first > 0 &&
                        two_long(lengths[a].first,lengths[b].first)) return true;
            }
        }
        LevelTest calc{rho,full,z,lengths};
        if (!calc.tiny() || calc.lower(0.30) <= add_hi(0.30,level_margin) ||
            calc.lower(0.25) <= add_hi(0.25,level_margin)) return false;
        return std::all_of(times.begin(),times.end(),[&](Box t) {
            return calc.covers(t.first,t.second,calc.lower(t.first));
        });
    }

    bool table_covers(std::array<Box,3> f) const {
        for (int i = 0; i < 3; ++i)
            if (two_long(f[i].first,f[(i+1)%3].first)) return true;
        IndexBox lo{},hi{};
        for (int i = 0; i < 3; ++i) {
            lo[i] = std::clamp(static_cast<int>(std::floor(mul_lo(f[i].first,table_size))),
                               0,table_size-1);
            hi[i] = std::clamp(static_cast<int>(std::floor(mul_hi(f[i].second,table_size))),
                               0,table_size-1);
        }
        bool any = false;
        for (int layer = 0; layer < 3; ++layer)
            for (int i = lo[0]; i <= hi[0]; ++i) {
                int total = table_size-2+layer;
                int first = std::max(lo[1],total-i-hi[2]);
                int last = std::min(hi[1],total-i-lo[2]);
                if (first > last) continue;
                int row = (layer*(table_size+1)+i)*(table_size+2);
                if (missing[row+last+1] != missing[row+first]) return false;
                any = true;
            }
        return any;
    }

    bool grouped(const Factors& f) const {
        if (f.size() < 3 || f.size() > 8) return false;
        if (f.size() == 3)
            return std::min({f[0].first,f[1].first,f[2].first}) > 0 &&
                   table_covers(tighten({f[0],f[1],f[2]}));
        if (f.size() <= 5) {
            int end = 1;
            for (std::size_t j = 1; j < f.size(); ++j) end *= 3;
            for (int assignment = 0; assignment < end; ++assignment) {
                std::array<Box,3> b{f.front(),Box{},Box{}};
                int code = assignment;
                for (std::size_t j = 1; j < f.size(); ++j, code /= 3)
                    b[code%3] = add(b[code%3],f[j]);
                if (b[1].first <= 0 || b[2].first <= 0 || b[0].first <= 0) continue;
                if (table_covers(tighten(b))) return true;
            }
        } else {
            // Keep one explicit factor in the third bin. Reuse subset sums
            // and try each unordered partition of the remaining factors once.
            std::array<Box,256> lengths{};
            int full = (1 << f.size())-1;
            for (int mask = 1; mask <= full; ++mask) {
                int bit = mask & -mask;
                lengths[mask] = add(lengths[mask^bit],f[std::countr_zero(unsigned(bit))]);
            }
            for (std::size_t j = 0; j < f.size(); ++j) {
                Box c = f[j];
                if (c.first <= 0 || c.first > 0.22) continue;
                int rest = full^(1<<j);
                int first = rest & -rest;
                for (int a = (rest-1)&rest; a; a = (a-1)&rest) {
                    if (!(a & first)) continue;
                    Box b = lengths[rest^a];
                    if (lengths[a].first > 0 && b.first > 0 &&
                        table_covers(tighten({lengths[a],b,c}))) return true;
                }
            }
        }
        return false;
    }

    static std::array<Box,3> tighten(std::array<Box,3> f) {
        auto base = f;
        for (int i = 0; i < 3; ++i) {
            Box c = residual(add(base[(i+1)%3],base[(i+2)%3]));
            f[i] = {std::max(base[i].first,c.first),std::min(base[i].second,c.second)};
        }
        return f;
    }

    bool nonzeta_transfer(const Factors& f) const { return grouped(f) || levels(f); }

    bool zeta_partition(const Factors& f) const {
        auto ls = subset_lengths(f);
        int full = (1 << f.size())-1;
        for (int b = 0; b <= full; ++b)
            if (ls[b].second < sub_lo(half,boundary_margin) &&
                ls[full^b].second < sub_lo(add_lo(quarter,rho),boundary_margin)) return true;
        return false;
    }

    bool zeta_transfer(const Factors& primes, Real cutoff, bool allow_levels) const {
        Box used = sum(primes);
        if (used.first > add_hi(0.75,boundary_margin)) return true;
        auto ls = subset_lengths(primes);
        int size = 1 << primes.size();
        for (int m = 1; m < size; ++m) {
            Box b = ls[m];
            if (b.first > add_hi(sub_hi(half,rho),boundary_margin) &&
                b.second < sub_lo(half,boundary_margin)) return true;
            if (b.first > add_hi(quarter,boundary_margin) &&
                b.second < sub_lo(add_lo(quarter,rho),boundary_margin)) return true;
        }
        if (cutoff < sub_lo(rho,boundary_margin) && zeta_partition(primes)) return true;
        if (!allow_levels) return false;
        // The distinguished zeta factor can be H or an auxiliary Heath–Brown
        // factor. A second zeta factor is handled by the two-zeta lemma.
        Real z_hi = std::min(add_hi(half,boundary_margin),residual(used).second);
        return bisect_cover(quarter,z_hi,0.05,0.004,[&](Real lo,Real hi) {
            Factors f = primes;
            f.push_back(residual(add(used,{lo,hi})));
            return levels(f,{lo,hi});
        });
    }

    bool nonzeta_sifted(const Factors& f, Real cutoff) const {
        Box used = sum(f);
        Factors merged = f;
        merged.push_back(residual(used));
        if (nonzeta_transfer(merged)) return true;
        if (used.second >= sub_lo(0.75,boundary_margin)) return false;

        // Separate H (adjoining short factors until the next would exceed 1/4)
        // from the rest of the auxiliary product.
        Real lo = std::max(0.,sub_lo(quarter,std::min(cutoff,quarter)));
        Real hi = std::min(quarter,residual(used).second);
        auto pieces = [&](Real a,Real b) {
            Factors split = f;
            split.push_back({a,b});
            split.push_back(residual(add(used,{a,b})));
            return split;
        };
        if (cover(lo,hi,0.005,[&](Real a,Real b){return grouped(pieces(a,b));})) return true;
        return f.size() <= 3 && bisect_cover(lo,hi,0.03,0.004,[&](Real a,Real b) {
            return nonzeta_transfer(pieces(a,b));
        });
    }

    template <class Check>
    bool two_pieces(Box parent, Real minimum, const Check& check) const {
        return bisect_cover(div_lo(parent.first,2),quarter,0.03,minimum,[&](Real lo,Real hi) {
            Box rest{std::max(0.,sub_lo(parent.first,hi)),
                     std::min(hi,std::max(0.,sub_hi(parent.second,lo)))};
            return rest.first > rest.second || check(Box{lo,hi},rest);
        });
    }

    bool hb_single(Box prime, const Factors& rest) const {
        if (prime.first <= add_hi(quarter,boundary_margin) ||
            prime.second >= sub_lo(half,boundary_margin)) return false;
        Factors z_rem = rest;
        z_rem.push_back({0,sub_hi(prime.second,quarter)});
        if (!zeta_partition(z_rem) &&
            !bisect_cover(quarter,prime.second,0.05,0.004,[&](Real lo,Real hi){
                Factors f = rest;
                f.push_back({std::max(0.,sub_lo(prime.first,hi)),sub_hi(prime.second,lo)});
                return levels(f,{lo,hi});
            })) return false;
        if (!two_pieces(prime,0.004,[&](Box a,Box b){
                Factors f = rest;
                f.insert(f.end(),{a,b});
                return nonzeta_transfer(f);
            })) return false;
        Real a_lo = std::max(div_lo(prime.first,3),0.125);
        Real a_hi = std::min(quarter,sub_hi(prime.second,quarter));
        return bisect_cover(a_lo,a_hi,0.03,0.005,[&](Real lo,Real hi) {
            Box remainder{std::max(quarter,sub_lo(prime.first,hi)),sub_hi(prime.second,lo)};
            return bisect_cover(div_lo(remainder.first,2),std::min(hi,remainder.second),
                                 0.03,0.005,[&](Real b,Real c){
                Box last{std::max(0.,sub_lo(remainder.first,c)),
                         std::min(c,sub_hi(remainder.second,b))};
                if (last.first > last.second) return true;
                Factors f = rest;
                f.insert(f.end(),{{lo,hi},{b,c},last});
                return nonzeta_transfer(f);
            });
        });
    }

    bool hb_double(Box a, Box b, Box c) const {
        auto eligible = [](Box p) {
            return p.first > add_hi(quarter,boundary_margin) &&
                   p.second < sub_lo(div_lo(1,3),boundary_margin);
        };
        if (!eligible(a) || !eligible(b)) return false;
        // For each decomposed prime, maximal short groups number at most two
        // below x^(1/3), or at most three in general. Three groups can occur
        // already above 3/8, which is outside the present range.
        auto one_zeta = [&](Box z,Box p) {
            return two_pieces(p,0.006,[&](Box s1,Box s2){
                if (zeta_partition({c,s1,s2,{0,sub_hi(z.second,quarter)}})) return true;
                return bisect_cover(quarter,z.second,0.05,0.006,[&](Real lo,Real hi){
                    return levels({c,s1,s2,{std::max(0.,sub_lo(z.first,hi)),
                                           sub_hi(z.second,lo)}},{lo,hi});
                });
            });
        };
        return one_zeta(a,b) && one_zeta(b,a) &&
               two_pieces(a,0.006,[&](Box a1,Box a2){
                   return two_pieces(b,0.006,[&](Box b1,Box b2){
                       return nonzeta_transfer({a1,a2,b1,b2,c});
                   });
               });
    }

    bool sifted_transfer(const Factors& primes, Real cutoff) const {
        if (unit_possible(sum(primes))) return false;
        if (cutoff <= classical_cutoff(primes)) return true;
        return zeta_transfer(primes,cutoff,primes.size() <= 4) &&
               nonzeta_sifted(primes,cutoff);
    }

    bool direct_transfer(const Factors& primes) const {
        Box used = sum(primes);
        Box rem = residual(used);
        Box last = primes.back();
        if (rem.second < sub_lo(mul_lo(2,last.first),boundary_margin)) {
            Factors all = primes;
            all.push_back({std::max(last.first,rem.first),rem.second});
            if (nonzeta_transfer(all)) return true;
            if (primes.size() <= 3) {
                for (std::size_t j = 0; j < all.size(); ++j) {
                    Factors rest = all;
                    rest.erase(rest.begin()+j);
                    if (hb_single(all[j],rest)) return true;
                }
            }
            if (primes.size() == 2 &&
                (hb_double(all[0],all[1],all[2]) || hb_double(all[0],all[2],all[1]) ||
                 hb_double(all[1],all[2],all[0]))) return true;
            return false;
        }
        return sifted_transfer(primes,last.second);
    }

    Real classical_cutoff(const Factors& primes) const {
        auto lengths = subset_lengths(primes);
        int full = (1 << primes.size())-1;
        Real best = 0;
        if (lengths[full].second < sub_lo(0.75,boundary_margin)) {
            for (int m = 0; m <= full; ++m) {
                if (lengths[m].second >= sub_lo(half,boundary_margin)) continue;
                Real n = lengths[full^m].second;
                Real cap = std::min(rho,sub_lo(add_lo(quarter,rho),n));
                best = std::max(best,sub_lo(cap,boundary_margin));
            }
        }
        return best;
    }

    Real cutoff(const Factors& primes, bool upgrade) const {
        Real limit = primes.back().first;
        Real best = std::min(classical_cutoff(primes),limit);
        if (upgrade && best == 0) {
            for (Real proposed : {std::min(limit,0.12),sub_lo(rho,boundary_margin),
                                  0.04,0.03,0.02,0.015}) {
                if (proposed <= 0 || proposed > limit) continue;
                if (sifted_transfer(primes,proposed)) return proposed;
            }
        } else if (upgrade && primes.size() == 2) {
            for (Real proposed : {0.10,0.08,0.07,0.06}) {
                if (proposed > limit || proposed <= add_hi(best,0.005)) continue;
                if (sifted_transfer(primes,proposed)) return proposed;
            }
        }
        return best;
    }

    bool odd_transfer(const Factors& primes, Real& loss, Real cap, Counts& counts,
                      int split) const {
        Box used = sum(primes);
        if (unit_possible(used)) {
            ++counts.odd_guards;
            return false;
        }
        Box last = primes.back();
        if (used.first > 1 || add_lo(used.first,last.first) > 1) return true;
        Real z = cutoff(primes,false);
        if ((z == 0 || (primes.size() == 3 && used.first > 0.52)) &&
            direct_transfer(primes)) return true;
        if (z == 0 && primes.size() == 3) z = cutoff(primes,true);
        if (z > 0) {
            Real step = primes.size() == 5 ? sub_step*1.25 : sub_step;
            return cover(z,last.second,step,[&](Real a,Real b){
                Factors v = primes;
                v.push_back({a,b});
                loss = add_hi(loss,even_loss(v,0,counts,false));
                return loss < cap;
            });
        }
        if (split == 0 || last.second-last.first < 0.0005) return false;
        Real mid = std::midpoint(last.first,last.second);
        Factors v = primes;
        v.back().second = mid;
        if (!odd_transfer(v,loss,cap,counts,split-1)) return false;
        v.back() = {mid,last.second};
        return odd_transfer(v,loss,cap,counts,split-1);
    }

    Real even_loss(const Factors& primes, int split, Counts& counts, bool root) const {
        Box used = sum(primes);
        if (unit_possible(used)) {
            ++(root ? counts.root_guards : counts.even_guards);
            return full_loss(primes,used);
        }
        if (used.first > 1 || add_lo(used.first,primes.back().first) > 1) return 0;
        if (direct_transfer(primes)) return 0;
        Real full = full_loss(primes,used);
        if (full == 0 || primes.size() > 4) return full;
        Real z = cutoff(primes,primes.size() == 2);
        if (z > 0) {
            Real loss = 0;
            Real step = primes.size() == 4 ? sub_step*1.25 : sub_step;
            if (cover(z,primes.back().second,step,[&](Real a,Real b){
                Factors v = primes;
                v.push_back({a,b});
                return odd_transfer(v,loss,full,counts,primes.size() == 2 ? 2 : 0);
            })) return loss;
        }
        if (split == 0) return full;
        Factors midpoint = primes;
        for (auto& [lo,hi] : midpoint) lo = hi = std::midpoint(lo,hi);
        if (!direct_transfer(midpoint)) return full;
        int widest = 0;
        for (std::size_t i = 1; i < primes.size(); ++i)
            if (primes[i].second-primes[i].first > primes[widest].second-primes[widest].first)
                widest = static_cast<int>(i);
        Factors pieces = primes;
        Real mid = std::midpoint(pieces[widest].first,pieces[widest].second);
        pieces[widest].second = mid;
        Real left = even_loss(pieces,split-1,counts,false);
        pieces[widest] = {mid,primes[widest].second};
        return std::min(full,add_hi(left,even_loss(pieces,split-1,counts,false)));
    }
};

void require(bool valid, const char* message) {
    if (!valid) throw std::runtime_error(message);
}

void self_test() {
    require(std::numeric_limits<Real>::is_iec559 && std::numeric_limits<Real>::digits == 53 &&
            std::fegetround() == FE_TONEAREST,"IEEE-754 binary64 round-to-nearest required");
    volatile Real probe = 0x1.999999999999dp-4;
    Real a = probe;
    Real b = up(a);
    require(1/a == 1/b && sub_hi(div_hi(1,a),div_lo(1,b)) > 0 &&
            sub_lo(b,a) > 0 && sub_hi(b,a) > 0,"reciprocal width test failed");
    Real step = std::numeric_limits<Real>::denorm_min();
    for (Real x : {-1.,-step,-0.,0.,step,1.,a,b})
        require(up(x) == std::nextafter(x,inf) && down(x) == std::nextafter(x,-inf),
                "binary64 neighbor disagrees with nextafter");
    require(sub_hi(step,0) > 0 && div_hi(step,2) > 0 && mul_hi(step,0.5) > 0,
            "positive subnormal upper width was lost");
    require(log_lo(1.5) < 0.4054651081081644 && log_hi(1.5) > 0.4054651081081644,
            "log enclosure test failed");
    Factors witness{{.400,.405},{.295,.300},{.195,.200},{.095,.105}};
    require(unit_possible(sum(witness)) && full_loss(witness,sum(witness)) > 0,
            "even cofactor-1 witness was skipped");
    witness = {{.400,.405},{.295,.300},{.300,.310}};
    require(unit_possible(sum(witness)),"odd cofactor-1 witness was skipped");
    Real end = 0;
    require(cover(div_lo(50,1000),half,1./800,[&](Real lo,Real hi) {
        if (end != 0 && end != lo) return false;
        end = hi;
        return true;
    }) && end == half,"outer endpoint coverage failed");
    for (int k = 1; k <= max_power; ++k)
        require(slope_scale % (2*k) == 0,"non-exact slope scale");
}

int read_number(std::string_view input) {
    int result = 0;
    const auto parsed = std::from_chars(input.data(),input.data()+input.size(),result);
    require(parsed.ec == std::errc{} && parsed.ptr == input.data()+input.size() && result > 0,
            "grid sizes and thread count must be positive integers");
    return result;
}

}  // namespace

int main(int argc, char** argv) try {
    self_test();
    if (argc == 2 && std::string_view(argv[1]) == "--self-test") {
        std::cout << "Outward arithmetic, endpoint coverage, and simplex witnesses passed.\n";
        return 0;
    }
    // Optional flags: --certificate=FILE writes every root cell; --cell=I,J
    // recomputes the single root cell (I,J) and prints it in the same format.
    std::vector<std::string_view> args;
    std::string_view certificate_path, cell_spec;
    for (int i = 1; i < argc; ++i) {
        std::string_view a(argv[i]);
        if (a.starts_with("--certificate=")) certificate_path = a.substr(14);
        else if (a.starts_with("--cell=")) cell_spec = a.substr(7);
        else args.push_back(a);
    }
    require(args.size() <= 4,
            "usage: certify_21 [49|50] [outer-grid] [inner-grid] [threads]"
            " [--certificate=FILE] [--cell=I,J]");
    int rho = args.size() > 0 ? read_number(args[0]) : 49;
    require(rho == 49 || rho == 50,"rho must be 49 or 50 thousandths");
    int outer = args.size() > 1 ? read_number(args[1]) : (rho == 49 ? 750 : 800);
    int inner = args.size() > 2 ? read_number(args[2]) : 350;
    unsigned threads = args.size() > 3 ? read_number(args[3]) :
                                         std::max(1u,std::thread::hardware_concurrency());
    Sieve sieve(rho,inner);
    sieve.build_table(threads);
    if (!cell_spec.empty()) {
        auto comma = cell_spec.find(',');
        require(comma != std::string_view::npos,"--cell expects I,J");
        std::size_t i = 0, j = 0;
        auto p1 = std::from_chars(cell_spec.data(),cell_spec.data()+comma,i);
        auto p2 = std::from_chars(cell_spec.data()+comma+1,cell_spec.data()+cell_spec.size(),j);
        require(p1.ec == std::errc{} && p2.ec == std::errc{},"--cell expects I,J");
        auto bands = sieve.outer_bands(outer);
        require(j <= i && i < bands.size(),"--cell index out of range");
        Counts c = sieve.root_cell(bands,i,j);
        std::printf("%zu %zu %a %a %a %a %a %llu %llu %llu\n",i,j,bands[i].first,
                    bands[i].second,bands[j].first,bands[j].second,c.loss,
                    static_cast<unsigned long long>(c.root_guards),
                    static_cast<unsigned long long>(c.even_guards),
                    static_cast<unsigned long long>(c.odd_guards));
        return 0;
    }
    std::FILE* certificate = nullptr;
    if (!certificate_path.empty()) {
        certificate = std::fopen(std::string(certificate_path).c_str(),"w");
        require(certificate != nullptr,"cannot open certificate file");
    }
    Counts total = sieve.run(outer,threads,certificate);
    if (certificate) std::fclose(certificate);
    std::cout << "exponent=" << 500+rho << "/1000 grid=" << outer << 'x' << inner
              << " root_guards=" << total.root_guards << " even_child_guards=" << total.even_guards
              << " odd_child_guards=" << total.odd_guards
              << " strict_upper_loss=" << std::setprecision(17) << total.loss
              << " margin_lower=" << sub_lo(1,total.loss)
              << " exact_upper_loss=" << std::hexfloat << total.loss << '\n';
    return total.loss < 1 ? 0 : 1;
} catch (const std::exception& e) {
    std::cerr << "certify_21: " << e.what() << '\n';
    return 2;
}
