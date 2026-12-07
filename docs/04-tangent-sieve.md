# A lower sieve for primes between consecutive squares

Let $I_n=(n^2,(n+1)^2)\cap\mathbb N$, let $R$ count its integers with least prime factor greater than $n/2$, and let $B$ count the prime pairs $n/2<p\le n<q$ with $pq\in I_n$. For $n\ge7$ the prime count is exactly $R-B$. Indeed, if $p>n/2$ is the least prime factor of a composite survivor, then $p\ge4$ and $p^3\ge(2p)^2\ge(n+1)^2$. Its cofactor must be prime. The smaller factor uniquely determines the ordered pair, and $q\le2n+1$. [Lean identity](../LegendreConjecture/TangentSieve.lean)

## A computable lower bound

For $m\in I_n$ write $k(m)=\#\{p\le n/2:p\mid m,\ p\text{ prime}\}$. Take an odd positive order $r$ and put

$$
L_r=\sum_{m\in I_n}\sum_{j=0}^{r}(-1)^j\binom{k(m)}j.
$$

For $z\le n/2$ let $U_z$ count all integer pairs $n/2<p\le n<q$ with $pq\in I_n$ for which neither factor has a prime divisor at most $z$. Then

$$
\#\{p\in I_n:p\text{ prime}\}\ \ge\ L_r-U_z .
$$

An integer with $k=0$ contributes one to $L_r$. An integer with $k>0$ contributes $-\binom{k-1}{r}$. Hence $L_r\le R$, while every pair counted by $B$ survives in $U_z$. Lean proves the inequality and produces a prime from the hypothesis $L_r>U_z$. At $n=10^6$, $r=7$, $z=31$, the two terms are $76{,}267$ and $32{,}317$. Their difference certifies a lower bound of $43{,}950$ in exact integer arithmetic. An independent segmented sieve counts $72{,}413$. The script evaluates these finite sums outside Lean. [Lean proof](../LegendreConjecture/TangentSieve.lean) · [Reproduce the calculation](../scripts/check_tangent_sieve.py)

## Uniform cost of truncation

If $k>0$, the binomial theorem gives $2^r\binom{k-1}{r}\le3^k$. Split the $k$ distinct small prime divisors of $m$ into two groups with sizes differing by at most one. Their products divide $m$ jointly, so one product $d$ is at most $n$. Its group $t$ has $k\le 2|t|+1$ and $3^k\le3\cdot9^{|t|}$. Each such $d$ has at most $2n/d+1\le3n/d$ multiples in $I_n$. Summing over groups yields the finite estimate

$$
0\le 2^r(R-L_r)\le9n\prod_{p\le n/2}\left(1+\frac9p\right).
$$

Mertens' bound on $\sum_{p\le x}1/p$ makes the product $O((\log n)^9)$. Taking odd $r\ge20\log\log n$ therefore gives $R-L_r=O(n/(\log n)^4)$, uniformly for large $n$. [Mertens' theorems](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/)

## Counting the two-factor upper bound on rational lines

Take $z=\lfloor n^{1/4}\rfloor$. The following asymptotic argument gives $U_z\ll n(\log\log n)^4/(\log n)^2$. Lean checks the tangent-strip estimate and the two forbidden residues on each line. The passage from these finite facts to the asymptotic estimate is given here.

1. Partition $(n/2,n]$ into blocks of at most $L=\lfloor\sqrt n\rfloor$ consecutive integers. For a block starting at $u$, put $Q=\lceil\sqrt L\rceil$. Dirichlet approximation gives integers $1\le b\le Q$ and $1\le a\le5Q$ with $|bn^2/u^2-a|\le1/(Q+1)$. For $p=u+t$ and $pq\in I_n$, one has the exact identity

   $$
   ap+bq-(au+bn^2/u)
   =(a-bn^2/u^2)t+b\frac{n^2t^2}{u^2p}+b\frac{pq-n^2}{p}.
   $$

   The first term has magnitude at most $Q$. The other terms lie in $[0,8b]$ and $[0,4b]$. Thus all integer intercepts $c=ap+bq$ lie in an interval of length $14Q$. There are $O(n^{3/4})$ block-line intersections in total.

2. On an occupied line divide $a,b,c$ by $\gcd(a,b)$. The integer solutions are $(p,q)=(x+bs,y-as)$ with $s\in\mathbb Z$. The block restricts $s$ to an interval. The product is a concave quadratic, so the two square boundaries leave at most two intervals of consecutive parameters. The sum of their lengths, counted in integer points, is $O(n)$ since each $p$ allows at most four $q$. For each prime $\ell\nmid 2abc$, divisibility of either coordinate excludes exactly two residue classes of $s$ modulo $\ell$. They are distinct because $ax+by=c$.

3. Write $h=\log\log n$, $w=n^{1/(1000h)}$ and $K=2\lceil12h\rceil$. For large $n$ we have $2\le w\le z$. In any parameter interval with $T$ integer points, sieve out only the good primes $\ell\le w$ with $\ell\nmid 2abc$. For a product of $j$ distinct good primes the Chinese remainder theorem gives $2^j$ forbidden simultaneous classes. The intersection count therefore differs from $T\,2^j/\prod\ell$ by at most $2^j$. Even-order Bonferroni gives an upper bound. Its total rounding error is at most $(K+1)(2w)^K\le n^{1/16}$ for large $n$.

4. The truncated main term exceeds the full Euler product times $T$ by at most $T S^{K+1}/(K+1)!$, where $S=\sum_{\ell\le w}2/\ell\le3h$ for large $n$. This follows by applying the same two successive Bonferroni bounds to independent events of probabilities $2/\ell$ at the good primes. The factorial estimate makes this error $O(T/(\log n)^4)$. Also

   $$
   \prod_{\substack{\ell\le w\\\ell\nmid 2abc}}\left(1-\frac2\ell\right)
   \le \prod_{\ell\le w}\left(1-\frac1\ell\right)^2
       \prod_{\ell\mid 2abc}\left(1-\frac1\ell\right)^{-2}
   \ll\frac{h^4}{(\log n)^2}.
   $$

   Indeed $2abc\ll nQ^3$. For its prime divisors up to $\log n$ the inverse product costs $O(h^2)$ by Mertens. The larger divisors cost $O(1)$ since there are $O(\log n)$ of them and each reciprocal is at most $1/\log n$. Summing the interval bounds gives $U_z\ll n h^4/(\log n)^2+n^{13/16}$, as claimed. [Mertens' theorems](https://terrytao.wordpress.com/2013/12/11/mertens-theorems/)

## The remaining inequality

With these choices the deficit of the finite lower bound is $(R-L_r)+(U_z-B)=O(n(\log\log n)^4/(\log n)^2)$ in every interval. For example, a uniform lower estimate $L_r\ge n/(\log n)^{3/2}$ would force a prime for all sufficiently large $n$. The product estimate above controls $R-L_r$. It supplies no lower bound of this size for $L_r$ itself. Proving positivity for every $n$ still requires a pointwise estimate for the signed divisibility sum and coverage of any finite range below its cutoff.

One attempted lower estimate keeps only divisors $d\le n$ in the exact Möbius formula for $R$. At $n=1025$ these terms give $206$, whereas $R=178$. In detail, sum $\mu(d)(\lfloor(n^2+2n)/d\rfloor-\lfloor n^2/d\rfloor)$ over $1\le d\le n$ whose prime divisors are at most $n/2$. The omitted terms contribute $-28$. Thus the fact that each $d>n$ occurs at most twice in the interval does not justify dropping their signed contribution.

## Pairing complementary divisors

A second attempt uses the weight
$$
 W_n(m)=\sum_{d\mid m,\ d\le n}\mu(d)\left(\tfrac12\log m-\log d\right),
 \qquad T(n)=\sum_{m\in I_n} W_n(m).
$$
For $m\in I_n$, precisely one divisor in each complementary pair $d,m/d$ is at most $n$. If $\mu(m)=-1$, the two Möbius values are opposites and the two logarithmic factors are opposites. Their contributions agree. The full divisor sum is $\Lambda(m)$ by Möbius inversion. A prime power with $\mu(m)=-1$ must itself be prime. Lean consequently proves the exact identity
$$
 2\sum_{m\in I_n,\ \mu(m)=-1}W_n(m)
 =\sum_{p\in I_n,\ p\ \mathrm{prime}}\log p.
$$
It also proves that $W_n(aq)=\Lambda(a)$ when $a>1$, $q>n$ is prime and $aq\in I_n$. Every divisor counted in that case divides $a$, and every divisor of $a$ is counted. [Lean proofs](../LegendreConjecture/FoldedDivisors.lean)

### The total weight

One can prove $T(n)=2n+o(n)$ as $n\to\infty$ through all integers. The following is a written argument. The Lean theorems above cover the exact finite identities.

Put $A=n^2$, $B=n^2+2n$ and $M(d)=\lfloor B/d\rfloor-\lfloor A/d\rfloor$. Replacing $\tfrac12\log m$ by $\log n$ changes the total by at most $n^{-1}\sum_{d\le n}M(d)\le 1+2\sum_{d\le n}1/d$. Interchanging the sums leaves $\sum_{d\le n}\mu(d)\log(n/d)M(d)$. The contribution from $2n/d$ in $M(d)$ is $2n+o(n)$ by Ramaré's Theorem 1.5 for $\sum_{d\le n}\mu(d)\log(n/d)/d$. [Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*](https://ramare-olivier.github.io/Maths/mcom2914.pdf)

It remains to bound the contribution from $\{A/d\}-\{B/d\}$, where braces denote fractional part. Fix $0<\alpha<\beta\le1$, take $X=A$ or $B$, and write $e(t)=\exp(2\pi i t)$. For each fixed nonzero integer $h$,
$$
 \sum_{\alpha n<d\le\beta n}\mu(d)e(hX/d)=o(n).
$$
Here is a prime-dilation proof that permits $X$ to vary with $n$. Set $b(d)=\mathbf1_{(\alpha n,\beta n]}(d)e(hX/d)$. For two distinct fixed primes $p,q$, the sum $\sum_k b(pk)\overline{b(qk)}$ has an interval of support and phase $hX(1/p-1/q)/k$. On that interval $k\asymp n$ and the absolute second derivative is bounded above and below by fixed positive multiples of $1/n$. The second derivative estimate gives $O_{h,p,q,\alpha,\beta}(\sqrt n)$. [Graham and Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)

For completeness, take a fixed finite set $P$ of primes, $S=\sum_{p\in P}1/p$, and $\omega_P(d)=\sum_{p\in P,\ p\mid d}1$. Counting multiples of $p$ and $pq$ gives $\sum_{d\le n}(\omega_P(d)-S)^2\le nS+O_P(1)$. Cauchy–Schwarz therefore bounds the cost of inserting $\omega_P(d)/S$ in the desired sum by $n/\sqrt S+o_P(n)$. After expanding over $p$, replace $\mu(pk)$ by $-\mu(k)$. Only $p\mid k$ can cause an error, of total size $O(n\sum_{p\in P}p^{-2})$ before division by $S$. A second Cauchy–Schwarz bounds the remaining sum before division by $S$ by
$$
 \sqrt n\left(\sum_{k\le n}\left|\sum_{p\in P}b(pk)\right|^2\right)^{1/2}.
$$
The diagonal in parentheses is at most $nS$, and the finitely many off-diagonal terms are $o_P(n)$ by the second derivative bound. Taking $n\to\infty$ first and then choosing $P$ with $S\to\infty$ proves the asserted cancellation. [Bourgain, Sarnak and Ziegler, finite bilinear criterion](https://arxiv.org/abs/1110.0992)

The same second derivative test on $hX/d$ gives unweighted equidistribution of $X/d$ modulo one on each fixed block. Hence the sawtooth $\{t\}-1/2$ can be replaced by a mean-zero trigonometric polynomial with arbitrarily small limiting mean absolute error on the block, also after multiplication by $\mu(d)$ since $|\mu(d)|\le1$. Each nonconstant Fourier mode has sum $o(n)$ by the preceding argument. Step-function approximation inserts the continuous weight $\log(n/d)$ on $[\alpha n,n]$. The discarded range $d\le\alpha n$ contributes at most $\sum_{d\le\alpha n}\log(n/d)=O(n\alpha(1+\log(1/\alpha)))$ for fixed $\alpha$ and large $n$. Taking $\alpha\downarrow0$ proves the claim about $T(n)$.

### Which composites still contribute

Let $C(n)=\sum_{m\in I_n,\ \mu(m)\ne-1}W_n(m)$. Then $T(n)-C(n)$ is half the sum of the logarithms of the primes in the interval. An upper bound $C(n)\le(2-\delta)n$ for some fixed $\delta>0$ and all sufficiently large $n$ would give a prime in every such interval. The total-weight asymptotic gives no estimate for $C(n)$ by itself.

One possible bound would come from discarding smooth composites of positive Möbius value as nonpositive. There is an exact counterexample beyond the first 1,024 intervals. At $n=1271$, the number $m=5\cdot7\cdot11\cdot13\cdot17\cdot19=1{,}616{,}615$ lies between the squares and has $\mu(m)=1$. Multiplying $(m/d^2)^{\mu(d)}$ over its divisors $d\le1271$ gives $9{,}785{,}166{,}015{,}625/104{,}329>1$. This product is $\exp(2 W_n(m))$, so this six-prime composite contributes strictly positive weight. Lean verifies the factor set, interval membership and strict positivity using this rational product. An upper bound on the total contribution of the remaining composites is unresolved. [Exact certificate](../LegendreConjecture/FoldedDivisors.lean)
