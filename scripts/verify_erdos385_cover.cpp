// Replay the cover of the integer cells [t²,(t+1)²) for first <= t < stop.
// g++ -O3 -std=c++20 -Wall -Wextra -Werror verify_erdos385_cover.cpp -o cover
// cover first stop constant
#include <algorithm>
#include <bit>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using U = std::uint64_t;
using Wide = unsigned __int128;
constexpr U stop_limit = U{1} << 32;
constexpr U centers = 1024;
constexpr U chunk = U{1} << 22;

U parse(std::string_view arg) {
    U x = 0;
    auto [p, ec] = std::from_chars(arg.data(), arg.data()+arg.size(), x);
    if (ec != std::errc{} || p != arg.data()+arg.size())
        throw std::invalid_argument("expected an unsigned decimal integer");
    return x;
}

// Only used for differences of squares below 2^44.
U root(U x) {
    U r = static_cast<U>(std::sqrt(static_cast<double>(x)));
    while (r*r > x) --r;
    while ((r+1)*(r+1) <= x) ++r;
    return r;
}

std::vector<U> odd_primes(U limit) {
    std::vector<bool> live(limit+1, true);
    std::vector<U> out;
    for (U p=3; p<=limit; p+=2) {
        if (!live[p]) continue;
        out.push_back(p);
        for (U m=p*p; m<=limit; m+=2*p) live[m]=false;
    }
    return out;
}

// Odd integers in a slab of possible prime factors, stored in both directions.
// The mirrored bits allow 64 pairs around a chosen center to be tested at once.
struct Sieve {
    U base, count;
    std::vector<U> forward, backward;

    Sieve(U first, U stop) {
        const U pad = root((2*centers+1)*(stop+centers))+centers+512;
        base = first > pad ? (first-pad) & ~U{1} : 0;
        count = ((stop+pad-base+127)/128)*64;
        const U top = base+2*count-1;
        forward.assign(count/64+1, ~U{0});
        backward.assign(count/64+1, 0);
        if (base==0) forward[0] &= ~U{1};
        for (U p: odd_primes(root(top))) {
            U x = std::max(p*p, ((base+p)/p)*p);
            if (!(x&1)) x+=p;
            for (; x<=top; x+=2*p) {
                U i = (x-base)/2;
                forward[i/64] &= ~(U{1} << (i%64));
            }
        }
        for (U i=0; i<count; ++i) {
            U j=count-1-i;
            backward[j/64] |= ((forward[i/64] >> (i%64)) & 1) << (j%64);
        }
    }

    bool prime(U x) const {
        if (!(x&1) || x<=base || x>=base+2*count) return false;
        U i=(x-base)/2;
        return (forward[i/64] >> (i%64)) & 1;
    }
    static U word(const std::vector<U>& bits, U start) {
        const U off=start%64, i=start/64;
        return off ? (bits[i] >> off) | (bits[i+1] << (64-off)) : bits[i];
    }
    U pairs(U p, U q) const {
        if (p<=base || q>=base+2*count) throw std::logic_error("sieve bounds");
        return word(backward, count-1-(p-base)/2) & word(forward, (q-base)/2);
    }
};

struct Counts {
    U cells=0, pieces=0, alternate=0, max_center=0, max_pieces=0;
};

// t >= 2. The current endpoint is n = t² + u. At center c=t+k the product
// c²-d² lies below n precisely for d² > c²-n. The reach decreases with d.
U cover_next(const Sieve& sieve, U t, U u, U h, Counts& stats) {
    for (U k=1; k<=centers; ++k) {
        const U c=t+k, delta=k*(2*t+k)-u;
        U d=root(delta)+1;
        if (!((d+c)&1)) ++d;
        for (; d*d+d+h<delta+c; d+=128) {
            const U hits=sieve.pairs(c-d,c+d);
            if (!hits) continue;
            d+=2*std::countr_zero(hits);
            if (d*d+d+h>=delta+c) break;
            const U p=c-d, q=c+d;
            // Validate every actual certificate directly against the original
            // inequalities in wide integers, independently of the bit search.
            const Wide n=Wide(t)*t+u, m=Wide(p)*q;
            const U length=p-h-(d*d-delta);
            if (!sieve.prime(p) || !sieve.prime(q) || p>q || !length ||
                m>=n || m+p<=n+length-1+h)
                throw std::logic_error("invalid cover certificate");
            ++stats.pieces;
            stats.alternate+=k>1;
            stats.max_center=std::max(stats.max_center,k);
            return length;
        }
    }
    std::cerr << "Search incomplete at t=" << t << " u=" << u << " h=" << h << '\n';
    throw std::runtime_error("no certificate within center budget");
}

// The exact target is max(0, t - constant * ceil(t^(3/4))).
U margin(U t, U constant) {
    const Wide cube=Wide(t)*t*t;
    auto fourth=[](U x) { return Wide(x)*x*x*x; };
    U y=static_cast<U>(std::sqrt(static_cast<double>(t)*std::sqrt(static_cast<double>(t))));
    while (fourth(y)<cube) ++y;
    while (y && fourth(y-1)>=cube) --y;
    return t-std::min(t,constant*y);
}

void verify(U first, U stop, U constant) {
    if (first<2 || first>=stop || stop>stop_limit || constant<1 || constant>stop_limit)
        throw std::invalid_argument("require 2 <= first < stop <= 2^32 and 1 <= constant <= 2^32");
    Counts stats;
    for (U lo=first; lo<stop; lo+=chunk) {
        const U hi=std::min(stop,lo+chunk);
        const Sieve sieve(lo,hi);
        for (U t=lo; t<hi; ++t) {
            const U h=margin(t,constant), old=stats.pieces;
            U u=0;
            while (u<=2*t) u+=cover_next(sieve,t,u,h,stats);
            ++stats.cells;
            stats.max_pieces=std::max(stats.max_pieces,stats.pieces-old);
        }
        if (hi<stop && (hi-first)%(16*chunk)==0)
            std::cerr << "Verified t < " << hi << '\n';
    }
    std::cout << "OK first=" << first << " stop=" << stop << " constant=" << constant
              << " cells=" << stats.cells << " pieces=" << stats.pieces
              << " alternate=" << stats.alternate << " max_center=" << stats.max_center
              << " max_pieces=" << stats.max_pieces << '\n';
}
} // namespace

int main(int argc, char **argv) {
    try {
        if (argc!=4) throw std::invalid_argument("usage: cover first stop constant");
        verify(parse(argv[1]),parse(argv[2]),parse(argv[3]));
    } catch(const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
