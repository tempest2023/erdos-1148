# Bounded Representations by Three Signed Squares and the Continued Fractions of Real Quadratic Forms

Tao REN  
AI Researcher<br>
tempest.ren@rein-protocol.org

## Abstract

We prove that every sufficiently large integer $n$ admits integers $x,y,z$ with $n=x^2+y^2-z^2$ and $\max(x^2,y^2,z^2)\le n$, as asked in Erdős Problem 1148. For every sufficiently large squarefree $d\equiv2,3\pmod4$, at least one reduced cycle of discriminant $4d$ contains two consecutive partial quotients equal to one. Such a cycle yields a bounded representation of $d$. Let $R(d)$ count all reduced states of discriminant $4d$. If every cycle avoids adjacent ones, a covering estimate and a count of pairs at fixed mixed trace give $R(d)\ll d^{1/2-\delta}$ for an absolute $\delta>0$. For every fixed $\epsilon>0$, congruence roots and a lower bound for quadratic character values at one give $R(d)\gg_\epsilon d^{1/2-\epsilon}$. A separate construction for fixed square classes extends the result to all sufficiently large integers. The proof is formalized in Lean and uses no equidistribution theorem.

## Introduction

Chojecki [Ch] proved that every sufficiently large integer $n$ has a representation $n=x^2+y^2-z^2$ with all three squares at most $n$. For nonsquare $n$, he applies the Duke equidistribution theorem in the form of Einsiedler, Lindenstrauss, Michel and Venkatesh [ELMV] to primitive forms of discriminant $4n$. An integral point in a suitable open set, followed by a parity correction, gives the three integers. An unconditional Lean proof using packet entropy and full support is also available [Lean].

Our argument starts from the period of a reduced quadratic irrational. We prove that, for each sufficiently large squarefree $d\equiv2,3\pmod4$, some reduced cycle of discriminant $4d$ contains two consecutive digits equal to one. When these digits occur, one of three successive states gives the parity needed to construct integers $x,y,z$ (Section 16). To force a hit, we count all reduced states at the same discriminant twice. Avoidance restricts both continued-fraction endpoints, and counting close pairs by their mixed trace bounds the number of states that can fit in the surviving boxes. Counting roots of quadratic congruences gives a larger lower bound. Section 17 proves the two bounds and deduces the representation theorem. Sections 18–20 give the discrete and analytic estimates used in Lean. Sections 8–9 explain how scaling and a separate construction for each small squarefree kernel extend the result to all sufficiently large integers.

The qualitative word hit itself also follows from [ELMV, Theorem 2.3 and the deduction immediately following it]. On the surface of forms of discriminant one, take a small relatively compact open neighborhood of $(X^2-XY-Y^2)/\sqrt5$. Its roots satisfy $-1<\alpha<0$ and $3/2<\beta<2$ throughout a sufficiently small neighborhood, with positive leading coefficient. These strict inequalities give reduction and force the first two regular continued-fraction digits of $\beta$ to be one: $1<1/(\beta-1)<2$. The normalized primitive forms of discriminant $4d$ eventually meet this neighborhood. Scaling preserves the roots, and the middle coefficient of the integral form is even since its discriminant is divisible by four. This gives precisely a state in the family of Section 16. The argument explains what equidistribution already implies; the proof below obtains the hit directly. Its fixed-trace count is related to the pair-counting basic lemma in [ELMV, Section 3]. Here it bounds the number of states in boxes covering a forbidden-word set.

## 1. Fixing one square

Call a representation $n=x^2+y^2-z^2$ by integers bounded if $\max\{x^2,y^2,z^2\}\le n$.

**Theorem 1.** Let $n\ge4$ be an integer and put $k=\lfloor\sqrt n\rfloor$. With $x=k$, a bounded representation exists if and only if $r=n-k^2\not\equiv2\pmod4$.

**Proof.** We have $0\le r\le2k$ since $n<(k+1)^2$. A difference of squares is congruent to 0, 1, or 3 modulo 4, which proves necessity.

If $r=2t+1$, take $y=t+1,z=t$. Their squares differ by $r$, and $0\le t\le k-1$. If $r=4t$, take $y=t+1,z=t-1$. The difference is $4t$ and $0\le t\le k/2$. Since $k\ge2$, we have $t+1\le k$ and $|t-1|\le k$. In both cases all three squares are at most $k^2$.

In particular, every $n\ge4$ congruent to 0 or 1 modulo 4 is represented, since $k^2$ also has one of these two residues. In each interval between consecutive squares, group the remainders starting at $r=0$ into blocks of four. Exactly three remainders in each complete block qualify. At most three remainders are left over in each interval, including the last, truncated interval. Up to $X$ the count is therefore $3X/4+O(\sqrt X)$, with one end correction for each of at most $1+\sqrt X$ intervals. This is the density achieved by fixing $x=k$.

## 2. Varying the first square

**Theorem 2.** For a nonnegative integer $n$, put $k=\lfloor\sqrt n\rfloor$. A bounded representation exists if and only if there are integers $x,u,v$ satisfying

<a id="eq-s2-1"></a>

$$
0\le x\le k,\quad 0\le u\le v,\quad u\equiv v\pmod2,\quad
u+v\le2k,\quad uv=n-x^2. \tag{1}
$$

**Proof.** Replace the coordinates by their absolute values. Since $x^2\le n$, we have $y^2-z^2\ge0$, so $y\ge z$. Taking $u=y-z,v=y+z$ gives $uv=n-x^2$ and $u+v=2y\le2k$. Conversely, put $y=(v+u)/2,z=(v-u)/2$. The parity condition gives integers satisfying $0\le z\le y\le k$, and $y^2-z^2=uv$ as required.

## 3. Factor bounds after shifting the square

**Theorem 3.** Let $n\ge0$ be an integer and $k=\lfloor\sqrt n\rfloor$. Suppose $j\ge0$ and $k\ge2j+2$ are integers. If $m=n-(k-j)^2=uv$ with $u,v\ge j+2$ of the same parity, then $n$ has a bounded representation.

**Proof.** Write $a=j+2$. The inequality $(u-a)(v-a)\ge0$ gives $a(u+v)\le m+a^2$. Also,

<a id="eq-s3-1"></a>

$$
m+a^2 \le 2k(j+1)-j^2+(j+2)^2
=2k(j+1)+4j+4\le2k(j+2). \tag{2}
$$

Hence $u+v\le2k$. Take $x=k-j$, interchange the factors to ensure $u\le v$, and apply Theorem 2.

**Theorem 4.** Let $n$ be an integer with $k=\lfloor\sqrt n\rfloor\ge8$. If $n$ has no bounded representation, all three of the following hold.

1. $n-k^2\equiv2\pmod4$.
2. $p=n-(k-1)^2$ is prime.
3. $m=n-(k-3)^2$ is prime or three times a prime.

**Proof.** The first condition follows from Theorem 1. Thus $p,m$ are positive odd integers and $m\ge6k-9>27$. If $p$ were composite, both factors in a nontrivial factorization would be odd and at least 3. Theorem 3 with $j=1$ would give a representation. This proves the second condition already for $k\ge4$.

If $m$ is composite, Theorem 3 with $j=3$ precludes a factorization with both factors at least 5. A nontrivial factorization must therefore have the form $m=3q$. If $q=cd$ were composite, take $3\le c\le d$. Since $m>27$, we have $d>3$, and $d$ is odd. Both factors in $m=(3c)d$ would be at least 5, a contradiction.

## 4. Counting the exceptions

**Corollary.** Let $E(X)$ count the integers in $[1,X]$ without a bounded representation. Then

<a id="eq-s4-1"></a>

$$
E(X)=O\!\left(\frac{X}{(\log X)^2}\right). \tag{3}
$$

In particular, the represented integers have natural density one.

**Proof.** Write $K=\lfloor\sqrt X\rfloor$ and discard the at most 63 integers with $k<8$. By Theorem 4, each exception yields primes $p,q$ and an integer $s\in\{1,3\}$ such that $m=sq$. Since $n<(k+1)^2$, we have $p<4k$ and $q\le m<8k$. Given $(p,q,s)$, we recover both unknowns by

<a id="eq-s4-2"></a>

$$
4k=sq-p+8,\qquad n=p+(k-1)^2. \tag{4}
$$

Thus each triple accounts for at most one exception. Writing $\pi(t)$ for the number of primes up to $t$ gives $E(X)\le63+2\pi(4K)\pi(8K)$.

Each prime in $(a,2a]$ divides $\binom{2a}{a}$ because the numerator $(a+1)\cdots(2a)$ contains the prime and the denominator $a!$ does not. Their product is at most $\binom{2a}{a}\le4^a$. Set $\vartheta(t)=\sum_{p\le t}\log p$ and sum over $a=1,2,4,\ldots,2^{h-1}$ to obtain $\vartheta(2^h)\le(2^h-1)\log4$. Rounding $t$ up to a power of two gives $\vartheta(t)\le2t\log4$. Primes at most $\sqrt t$ number at most $\sqrt t$, and each larger prime contributes at least $(\log t)/2$ to the logarithmic sum. Thus $\pi(t)\le\sqrt t+2\vartheta(t)/\log t=O(t/\log t)$, as required.

## 5. Scope of the prime conditions

The prime conditions of Theorem 4 are necessary for an exception. For $n=383$ both residuals are prime, $383-18^2=59$ and $383-16^2=127$, and $383=14^2+14^2-3^2$.

## 6. Formal statements for the elementary constructions

In `Erdos1148.lean`, `floor_construction` and `partial_result` verify Theorem 1 and its consequence, and `factor_criterion` verifies Theorem 2. Theorems 3 and 4 are implemented in `shifted_factors` and `two_prime_obstructions`. The identities and bounds used to recover an exception are `recover_from_residuals` and `residual_sizes`. Section 4 gives the combinatorial and asymptotic argument on paper.

## 7. Pointwise counting in a fixed real region

Write $Q=x^2+y^2-z^2$ and $B=\sqrt n$. By Theorem 1 it suffices to consider $n\equiv2,3\pmod4$. Set $X=x/B,\ T=(y-z)/B,\ V=(y+z)/B$ and take

<a id="eq-s7-1"></a>

$$
b(t)=\begin{cases}\exp(1-1/(1-t^2)),&|t|<1,\\0,&|t|\ge1,\end{cases}
 \; f(X)=b(100(X-0.75)),\; g(T)=b(100(T-0.50)). \tag{5}
$$

On the surface, $V=(1-X^2)/T$. Where $fg>0$, we have $0.74<X<0.76,\ 0.49<T<0.51$ and hence $0.82<V<0.93$. The coordinates $Y=(V+T)/2,\ Z=(V-T)/2$ are strictly inside the cube. To obtain a smooth compactly supported ambient weight, multiply by $h(V)$, with $h$ identically one on $[0.82,0.93]$ and supported in $(0.80,0.95)$. Such a cutoff is obtained by convolving the indicator of a slightly larger interval with a normalized smooth bump of small support. The resulting weight $w$ has value one at $(X,Y,Z)=(12,11,3)/16$. A change of variables gives the real density

<a id="eq-s7-2"></a>

$$
J_w=\int_{Q=1}w\,\frac{dS}{|\nabla Q|}
 =\frac12\int f(X)\,dX\int g(T)\,\frac{dT}{T}>0 . \tag{6}
$$

The substitution gives $dY\,dZ=\tfrac12\,dT\,dV$, and integration in $V$ supplies $1/T$. Dilation by $B$ multiplies surface area by $B^2$ and the gradient by $B$, giving the real main-term scale $B$.

### 7.1 Local densities and square factors

Every integer has a primitive representation without the real restriction. Choose $x\in\{0,1\}$ of parity opposite to $n$ and set $y=(n-x^2+1)/2,\ z=y-1$. We compute the primitive local density as the limit of the number of solutions modulo $p^a$ with at least one unit coordinate, divided by $p^{2a}$.

For an odd prime $p$ the substitution $(x,y,z)\mapsto(x,u,v)=(x,y-z,y+z)$ is invertible modulo $p$. Nonzero $u$ contributes $p(p-1)$ solutions, and $u=0$ contributes $p\#\{x:x^2=n\bmod p\}$. When $p\mid n$, remove the origin. Each remaining solution has a unit partial derivative, so at the next level two digits are free and the third is fixed by a nonsingular linear equation. There are $p^2$ lifts. With $\chi_p$ denoting the Legendre symbol, this gives

<a id="eq-s7-3"></a>

$$
\alpha_p^*(n)=
 \begin{cases}1+\chi_p(n)/p,&p\nmid n,\\1-p^{-2},&p\mid n.\end{cases} \tag{7}
$$

At 2, every solution in the remaining classes has an odd coordinate. The squares 0, 1 and 4 modulo 8 have multiplicities 2, 4 and 2. For $n\equiv2\pmod4$ the coordinates $x,y$ are odd and $n\bmod8$ determines the square of the third coordinate, giving 32 solutions. For $n\equiv3\pmod4$ $z$ is odd, $x,y$ are even, and their squares add to 0 or 4 as required, again giving 32. For $a\ge3$, pair the solutions modulo $2^a$ by adding $2^{a-1}$ to the first odd coordinate. This fixed-point-free involution toggles the bit of $Q$ at position $a$. One member of each pair has eight lifts and the other has none. The solution count quadruples at each step, so $\alpha_2^*=32/64=1/2$. Direct enumeration gives the same counts modulo 8, 16 and 32.

Write $n=ds^2$ with $d$ positive and squarefree. In the remaining residue classes $d\equiv2,3\pmod4$ and $s$ is odd. For odd primes write $\chi(p)=(d/p)$ and set $\chi(2)=0$. Rewriting an unramified factor as $(1-p^{-2})/(1-\chi(p)/p)$ gives the candidate primitive local product

<a id="eq-s7-4"></a>

$$
A(d,s)=\frac12\prod_{p>2}(1-p^{-2})\ L(1,\chi)
                 \prod_{p\mid s}(1-\chi(p)/p). \tag{8}
$$

Here $L(1,\chi)$ denotes the value obtained by approaching one from the right in the Euler factors at good primes. For each $\epsilon>0$ the finite correction product is at least $c_\epsilon s^{-\epsilon}$, since for all sufficiently large $p$ one has $1-1/p\ge p^{-\epsilon}$ and the remaining primes contribute a fixed positive factor. Section 17.4 supplies the lower bound for $L(1,\chi)$ uniform in $d$.

Let $W(n)$ and $P(n)$ be the weighted counts of all and primitive representations, respectively. Splitting by the greatest common divisor of the three coordinates gives exactly

<a id="eq-s7-5"></a>

$$
W(n)=\sum_{a^2\mid n}P(n/a^2). \tag{9}
$$

Removing this divisor preserves the normalized point. A representation of $d$ gives one in each of its square multiples. Theorem 5 treats the multiples $ds^2$ of each fixed kernel, including kernels that lack a bounded representation.

### 7.2 Fourier expansion and the remaining error

Expand the count of all representations directly. The remaining classes force $u=y-z$ to be odd and $x$ to have parity opposite to $n$. Conversely, for each positive odd $u$ set

<a id="eq-s7-6"></a>

$$
R_u(n)=\{r\bmod 2u:r\not\equiv n\pmod2,\ r^2\equiv n\pmod u\}. \tag{10}
$$

If $x\bmod 2u$ belongs to this set, then $v=(n-x^2)/u$ is odd and the integers $y,z$ are uniquely recovered. Thus in this region we have exactly

<a id="eq-s7-7"></a>

$$
W(n)=\sum_{u>0\ {\rm odd}}g(u/B)
       \sum_{r\in R_u(n)}\ \sum_{x\equiv r\ (2u)} f(x/B). \tag{11}
$$

Write $e(t)=e^{2\pi it}$ and $\widehat f(\xi)=\int f(t)e(-\xi t)dt$. Expand the periodic function of period $2u$ given by $\sum_j f((t+2uj)/B)$ into a Fourier series. Its coefficient at $h$ is $B\widehat f(hB/(2u))/(2u)$ by substitution. Repeated integration by parts gives absolute convergence. Thus $W=M_0+E$, where

<a id="eq-s7-8"></a>

$$
M_0=B\widehat f(0)\sum_{u>0\ {\rm odd}}\frac{g(u/B)}{2u}|R_u(n)|,
\quad
 E=B\sum_{u>0\ {\rm odd}}\frac{g(u/B)}{2u}
 \sum_{h\ne0}\widehat f(hB/(2u))\sum_{r\in R_u(n)}e(hr/(2u)). \tag{12}
$$

For fixed $h$, the argument $hB/(2u)$ stays bounded because $u\asymp B$. Bounding the root sum by $|R_u(n)|$ gives the same order as the zero-frequency term. The condition $M_0>0$ detects a modulus with roots. A contribution to $W(n)$ requires a root in the prescribed real interval.

**A sufficient estimate for this approach.** For the fixed functions $f,g$, suppose there exist $\eta>0,c>0,C>0$ such that for every sufficiently large remaining $n=ds^2$,

<a id="eq-s7-9"></a>

$$
M_0(n)\ge c B^{1-\eta/2},\qquad
 E(n)\ge-C B^{1-\eta}. \tag{13}
$$

Then $W(n)>0$. A weaker sufficient estimate would give, for each such $n$, both $M_0>0$ and $E\ge-(1-\delta)M_0$ for a fixed $\delta>0$. For primitive points it would suffice to establish $P(n)=c_w B A(d,s)+O_w(B^{1-\eta})$ and $A(d,s)\gg_w B^{-\eta/2}$, with $c_w>0$ and all constants independent of $d,s$.

### 7.3 Pointwise computations

Direct enumeration uses the congruence sum above. Points are counted where $fg>0$. The column $W$ is the direct weighted sum. In $M_0$ the integral $\int f$ was approximated by 10,000 midpoint samples. Values are rounded to six decimal places.

| $n$ | Points in region | Primitive points | $M_0$ (approx.) | $W$ (approx.) |
| --- | --- | --- | --- | --- |
| 30603 | 0 | 0 | 0 | 0 |
| 271803 | 0 | 0 | 0.040315 | 0 |
| 3006003 | 0 | 0 | 0.041591 | 0 |
| 27018003 | 0 | 0 | 0.196625 | 0 |
| 999983 | 0 | 0 | 0.042720 | 0 |
| 10000019 | 1 | 1 | 0.230424 | 0.521809 |

The first four inputs are $3s^2$ with $s=101,301,1001,3001$. The cases with positive zero-frequency term and zero weighted count exhibit complete cancellation at finite inputs.

The second row can be checked with integers alone. The interval is $386\le x\le396$ and the only odd values of $u$ are 257, 259, 261, 263 and 265. Only 259 and 263 admit eligible roots. Modulo 518 they are 112 and 406, and modulo 526 they are 178 and 348. All miss the interval, proving $M_0>0=W$ independently of quadrature. The last row contains the point $(2352,2202,617)$.

The Lean lemmas are `square_multiple` for closure under square multiplication, `primitive_unbounded` for primitive solutions with adjacent coordinates, and `patch_certificate` for the region inequalities. The two pointwise estimates for this narrow region remain conjectural. The proof of the main theorem uses the continued-fraction region in Section 16.

## 8. A pointwise theorem in each square class

**Theorem 5.** For every positive integer $d$ there is an $S(d)$ such that every integer $s\ge S(d)$ gives a bounded representation of $ds^2$.

First consider a construction by rounding a real root. For odd $s$ let $h$ equal zero for odd $d$ and one otherwise, and put $t=\sqrt{d-1}-h$. For sufficiently large $s$ one has $T=s+2t\sqrt s>0$. Choose the least integer $L$ with $L\ge 2\sqrt T$ and $L\equiv 1+s\pmod 4$. Then $0\le L-2\sqrt T<4$, giving

<a id="eq-s8-1"></a>

$$
0\le L^2/4-T < 2(L/2+\sqrt T)=O_d(\sqrt s) \tag{14}
$$

The smaller root of $a(L-a)=T$ differs from $L/2$ by $O_d(s^{1/4})$. Round it to the nearest $a\equiv1\pmod4$, a displacement of at most two. This changes $a(L-a)$ by $O_d(s^{1/4})$, since the linear coefficient is the difference of the roots and the quadratic coefficient has absolute value one. Thus $b=L-a\equiv s\pmod4$, $c=(ab-s)/2$ is even, $a,b\sim\sqrt s$ and $c=t\sqrt s+O_d(s^{1/4})$. Defining $M=\left(\begin{smallmatrix}a&c\\2&b\end{smallmatrix}\right)$, we have $M\equiv I\pmod2$ and $\det M=s$. Let $S$ have rows $(1,h)$ and $(h,h^2-d)$. Both diagonal entries are odd, so the diagonal entries of $H=M^\mathsf{T}SM$ have the same parity. The three independent entries of $H/s$ tend to $(1,\sqrt{d-1},-1)$. Writing $H=\left(\begin{smallmatrix}A&Y\\Y&C\end{smallmatrix}\right)$, take $x=(A-C)/2,\ y=Y,\ z=(A+C)/2$. Then $x^2+y^2-z^2=-\det H=ds^2$, and $(x,y,z)/s\to(1,\sqrt{d-1},0)$. When $d>1$ all three limiting coordinates have absolute value strictly below $\sqrt d$.

### 8.1 An integral construction

If $d=k^2$ is a square, use $(ks,0,0)$. Otherwise set $k=\lfloor\sqrt d\rfloor\ge1$ and

<a id="eq-s8-2"></a>

$$
L_0=k+1,\quad R=(1+d)(2L_0+1),\quad K=1000R+k+10. \tag{15}
$$

We may take $S(d)=\max(4,K^4)$. For even $s$, the integer $ds^2$ is a multiple of four and Theorem 1 applies. Suppose $s$ is odd. Set $m=\lfloor\sqrt s\rfloor,\ q=\lfloor\sqrt m\rfloor$, so $q\ge K$. Choose the unique member of $m+k+2,m+k+3$ as $L$ satisfying

<a id="eq-s8-3"></a>

$$
L\equiv 1+(s-1)/2+(1-d)\pmod2. \tag{16}
$$

Put $D=L^2-s-2km$. From $m^2\le s<(m+1)^2$ and $(k+3)^2\le m$ we obtain $0\le D\le 7m$. Set $j=\lfloor\sqrt D\rfloor$ and choose $w\in[j,j+3]$ so that $L-w\equiv1\pmod4$. Define

<a id="eq-s8-4"></a>

$$
a=L-w,\quad b=L+w,\quad c=(ab-s)/2. \tag{17}
$$

Then $a\equiv1\pmod4,\ b\equiv s+2(1-d)\pmod4$ and $c\equiv1-d\pmod2$. For the diagonal form $\operatorname{diag}(1,-d)$ the upper right entry of the change-of-basis matrix has precisely this parity. We have $ab-2c=s$.

Put $E=100(q+k+10)$. Since $j^2\le7m<7(q+1)^2$, we have $j\le3(q+1)$, and

<a id="eq-s8-5"></a>

$$
-6j-9\le 2(c-km)=D-w^2\le 2j+1. \tag{18}
$$

Hence $|a-m|,|b-m|,|c-km|\le(E-4)/2$. Since $q\ge K$, we also have $RE\le200Rq<q^2\le m$.

Write $F(x,y)=x^2-dy^2$. If $|i|,|j'|\le L_0$ and $|x-im|,|y-j'm|\le E$, factoring differences of squares gives

<a id="eq-s8-6"></a>

$$
|F(x,y)-(i^2-dj'^2)m^2|\le (1+d)(2L_0+1)mE<m^2 . \tag{19}
$$

Thus for $i^2-dj'^2\ne0$ the value $F(x,y)$ has the same sign. Apply this to $(x,y)=(a,2),(c,b),(a+c,2+b),(a-c,2-b)$. The corresponding coefficients $1,k^2-d,(1+k)^2-d,(1-k)^2-d$ have signs positive, negative, positive and negative, respectively. The error bound allows the extra constant 2 in each coordinate.

Set $A=a^2-4d,\ C=c^2-db^2,\ Y=ac-2db$. The first two signs give $A>0>C$ and the last two give $-2Y<A+C<2Y$. Both $A,C$ are odd. Taking $x=(A-C)/2,\ z=(A+C)/2$ gives

<a id="eq-s8-7"></a>

$$
x^2+Y^2-z^2=Y^2-AC=d(ab-2c)^2=ds^2. \tag{20}
$$

Since $|z|\le x$ and $|z|\le Y$, all three squares are at most $ds^2$. This proves the assertion for each fixed square class. For example, $271803=408^2+350^2-131^2$ satisfies all bounds even though the small region in Section 7 contains no point for this integer.

## 9. Reduction to squarefree integers

**Theorem 6.** The main theorem is equivalent to the existence of bounded representations for every sufficiently large positive squarefree integer.

One implication follows by restriction. Conversely write $n=ds^2$ with $d$ squarefree. This follows by strong induction: if $n=a^2b$ with $a\ge2$, then $0<b<n$, so apply induction to $b$ and incorporate $a$ in the square multiplier. Let $D$ be the squarefree threshold. If $d\ge D$, scale the coordinates representing $d$ by $s$. For the finitely many classes $1\le d\le D$ take a common threshold $T\ge1$ from Theorem 5, using 1 for an empty family. Once $n>DT^2$, a multiplier in a small class satisfies $s\ge T$. This gives a single threshold for all integers.

## 10. A region for squarefree discriminants with unrestricted parity

For an integral form $A U^2+2YUV+CV^2$ let $Y^2-AC=d>0$. Its discriminant is $4d$. If $A,C$ have the same parity, the inverse coordinate transformation is integral. The following region also controls the sizes and allows all parity patterns.

**Theorem 7.** If some positive rational $\lambda$ satisfies

<a id="eq-s10-1"></a>

$$
|A-\lambda|,\ |Y-\lambda|,\ |C+6\lambda|\le\lambda/1000, \tag{21}
$$

then $d$ has a bounded representation.

**Proof.** Apply the indicated integral change of basis $G$ of determinant one, replacing the coefficient matrix by $G^\mathsf{T}HG$. Negating the whole form or the middle coefficient preserves $Y^2-AC$. The last column gives the transformed and adjusted coefficients at the center $(1,1,-6)$.

| Parity | $G$ (rows) | Sign change | Central $(A',Y',C')$ |
| --- | --- | --- | --- |
| $A$ odd, $C$ even | $(1,1);(0,1)$ | None | $(1,2,-3)$ |
| $A$ even | $(2,1);(1,1)$ | Middle coefficient | $(2,1,-3)$ |
| $A,C$ both odd | $(3,-2);(2,-1)$ | Whole form | $(3,1,-2)$ |

The new diagonal entries agree modulo 2. In the three rows their residues are $A,A+C$, $C,A+C$ and $A,C$, respectively. Each center satisfies $A'>0>C'$ and $|A'+C'|<2Y'$ with margins at least one. Relative to $\lambda$ times the center, the error in each transformed coefficient is at most $25\lambda/1000$ because the sum of absolute coefficients in each linear expression is at most 25. The strict inequalities persist throughout the region. Take $x=(A'-C')/2,\ y=Y',\ z=(A'+C')/2$ and apply the calculation at the end of Theorem 5.

In particular, if $d=uv$ with $u>0$ and $|v-7u|\le u/1000$, then $d$ is represented. Take $(A,Y,C)=(u,u,u-v)$ and $\lambda=u$. There is no parity restriction on $u,v$. For example, $7013006=1001\cdot7006=2501^2+1003^2-498^2$ is squarefree since $1001=7\cdot11\cdot13,\ 7006=2\cdot31\cdot113$, and its square-interval remainder is 2 modulo 4.

**A sufficient condition for hitting the narrow region.** To apply Theorem 7 to all remaining squarefree $d$, it would suffice that each sufficiently large squarefree $d\equiv2,3\pmod4$ admit a form of discriminant $4d$ and a positive rational scale in this region. All integral bases are allowed. Equivalently, for some positive $A$ find $Y$ nearby such that $A\mid Y^2-d$ and $(A,Y,(Y^2-d)/A)$ satisfies the three inequalities. Choosing $Y=A$ gives the factor-ratio corollary, which does not cover large prime $d$. Sections 16 and 17 use a wider region. Theorem 6 handles the square multipliers.

### Formalization of Sections 8–10

Theorem 5 is `fixed_square_class`. The positive-integer decomposition and both directions of Theorem 6 are `squarefree_decomposition` and `statement_iff_squarefree`. Theorem 7 and its factor-ratio corollary are `unmarked_patch` and `near_seven_factors`. The numerical example is `example_271803`. These results are in `Erdos1148.lean`, which imports only Std.

## 11. Principal and nonprincipal forms

Section 10 allows all integral forms of the given discriminant. The principal form $U^2-dV^2$ gives a construction for one interval of remainders. For infinitely many other squarefree kernels, every integral basis of the principal form misses the required bounds.

**Theorem 8 (a principal-form construction).** Write $d=k^2+r$ with $r$ even and nonnegative, and set $F(U,V)=U^2+2kUV-rV^2=(U+kV)^2-dV^2$. If an integer $j$ satisfies

<a id="eq-s11-1"></a>

$$
F(1,j)\ge0,\qquad F(1,j+1)\le0,\qquad F(2,2j+1)\ge0, \tag{22}
$$

then $d$ has a bounded representation. In particular, for $k\ge1,\ k+1\le r,\ 9r\le12k+4$ one may take $j=1$. This interval imposes no condition on the prime factors of $d$.

**Proof.** Use the columns $(1,j),(1,j+1)$ as a new basis for $F$. The new coefficients are $A=F(1,j),\ C=F(1,j+1),\ Y=1+k(2j+1)-rj(j+1)$ and the basis has determinant one, so $Y^2-AC=d$. Both diagonal coefficients are odd and

<a id="eq-s11-2"></a>

$$
A+C-2Y=F(0,1)=-r\le0,\qquad A+C+2Y=F(2,2j+1)\ge0. \tag{23}
$$

Consequently $(x,y,z)=((A-C)/2,Y,(A+C)/2)$ satisfies $|z|\le x$ and $|z|\le y$. Taking $j=1$ reduces the three hypotheses to $1+2k-r\ge0,\ 1+4k-4r\le0,\ 4+12k-9r\ge0$, as claimed.

**Theorem 9 (descent obstruction for the principal form).** Suppose $k\ge2,\ d=k^2+2$. If $d=x^2+y^2-z^2$ is a bounded representation, then $x+z$ cannot equal $\pm(a^2-db^2)$ for coprime $a,b$. In particular its matrix

<a id="eq-s11-3"></a>

$$
H=\begin{pmatrix}z+x&y\\ y&z-x\end{pmatrix} \tag{24}
$$

cannot arise from the principal form or its negative by an integral change of basis of determinant $\pm1$.

**Proof.** First classify small odd values on primitive columns. Suppose $A=a^2-db^2$ is odd and $|A|\le2k$. Replace $a,b$ by their absolute values. Among primitive nonnegative columns giving $A$, minimize $b$. If $b=0$, then $a=1$ and $A=1$. Otherwise $b\ge1$. Put $h=a-kb$. If $h\le-1$, then $0\le a\le kb-1$ implies $A\le-2kb+1-2b^2<-2k$. If $h=0$, then $A=-2b^2$ is even. Hence $h\ge1$.

Using $(k^2+1)^2-dk^2=1$, make the integral substitution

<a id="eq-s11-4"></a>

$$
a'=(k^2+1)a-kdb,\qquad b'=(k^2+1)b-ka=b-kh . \tag{25}
$$

Its determinant is one, so it preserves primitivity, and expansion gives $a'^2-db'^2=A$. Minimality gives $|b-kh|\ge b$. Since $kh>0$, we obtain $kh\ge2b$. Therefore

<a id="eq-s11-5"></a>

$$
2k\ge A=2b(kh-b)+h^2\ge bkh+h^2 . \tag{26}
$$

For $b\ge2$ the right side exceeds $2k$, so $b=1$. Substitution shows that $h\ge2$ would imply $A>2k$. Hence $h=1$ and $A=2k-1$. The only possible small odd values are $1,2k-1$.

Each coordinate in a bounded representation has absolute value at most $k$. If $|x|=k$ or $|y|=k$, two squares differ by 2, impossible modulo 4. Also $z^2\le x^2$, so all absolute values are at most $k-1$. Checking squares modulo 4 for $d\equiv2,3\pmod4$ shows that $x+z$ is odd. Its absolute value is at most $2k-2$, hence would have to be one if it came from such a column. But then

<a id="eq-s11-6"></a>

$$
2k+1=k^2+2-(k-1)^2\le x^2-z^2=(x+z)(x-z)\le2k-2, \tag{27}
$$

a contradiction. The first column of a unimodular matrix is primitive, which proves the last assertion.

**Infinitely many squarefree instances.** Take $k=18t+1$ for $1\le t\le T$. Then $k^2+2$ is odd and is 3 modulo 9. For a prime $p\ge5$ the congruence $(18t+1)^2\equiv-2\pmod{p^2}$ has at most two residue classes. There are at most two roots modulo $p$, and at each the derivative $36(18t+1)$ is a unit. Substituting $t+pj$ gives a unique lift. The number of parameters with a square factor is therefore at most

<a id="eq-s11-7"></a>

$$
\sum_{5\le p\le18T+2}2(T/p^2+1)
 \le T/2+2\pi(18T+2). \tag{28}
$$

We used $\sum_{m\ge5}1/m^2\le\sum_{m\ge5}1/(m(m-1))=1/4$ and the upper bound $p^2\le k^2+2$ on the possible primes $p$. By Section 4 at least $T/2-O(T/\log T)$ parameters yield squarefree kernels. Each admits the explicit representation

<a id="eq-s11-8"></a>

$$
(18t+1)^2+2=(18t)^2+(6t+2)^2-(6t-1)^2 \tag{29}
$$

with all three squares bounded. Thus Theorem 9 rules out the principal form for infinitely many represented squarefree kernels. A prime example is $443=21^2+2=12^2+18^2-5^2$, whose primality follows by trial division up to 21.

For $k\ge4$, if $2k+1$ is composite then Theorem 3 with $j=1$ represents $k^2+2$ since $k^2+2-(k-1)^2=2k+1$. Section 17 counts reduced states across all classes.

The constructions and descent are formalized in `consecutive_shears`, `middle_remainders`, `small_odd_principal_norm` and `principal_obstruction`. The composite criterion is `offset_two_composite`; `nonprincipal_example` verifies 443. The squarefree parameter count is proved above.

## 12. Congruence windows and two low frequencies

Assume $k^2<d<(k+1)^2$ and $k\ge0$. Theorem 1 leaves the squarefree integers satisfying $d-k^2\equiv2\pmod4$.

**Theorem 10 (wide window).** Let $u\ge3$ be odd with $2u\le k$. If an integer $k-u+2\le x\le k$ satisfies $u\mid d-x^2$ and $x,d$ have opposite parity, then $d$ has a bounded representation.

**Proof.** Set $v=(d-x^2)/u$, a positive odd integer. From $d\le k^2+2k$ we obtain

<a id="eq-s12-1"></a>

$$
d-x^2\le k^2+2k-(k-u+2)^2=u(2k-u)-2k+4u-4\le u(2k-u). \tag{30}
$$

Hence $v+u\le2k$, and $y=(v+u)/2,z=(v-u)/2$ works. Two certificates are

<a id="eq-s12-2"></a>

$$
443=18^2+12^2-5^2,\qquad271803=518^2+252^2-245^2, \tag{31}
$$

both with $u=7$.

**Theorem 11 (full geometric window).** For any positive odd $u$, if $|u-k-1|\le x\le k$ and the congruence and parity conditions above hold, there is a bounded representation. Moreover, for $d\equiv2,3\pmod4$ the following condition is necessary and sufficient:

<a id="eq-s12-3"></a>

$$
\exists\text{ odd }1\le u\le k,\quad
 \exists x\in[k+1-u,k]\cap\mathbb Z,\qquad
 x^2\equiv d\pmod u,\quad x\not\equiv d\pmod2. \tag{32}
$$

**Sufficiency.** If $u+v>2k$ then parity gives $u+v\ge2k+2$. Thus

<a id="eq-s12-4"></a>

$$
d=x^2+uv\ge x^2+(k+1)^2-(u-k-1)^2\ge(k+1)^2, \tag{33}
$$

a contradiction. **Necessity.** Take absolute values in a bounded representation. Then $x,y\ge z$ and $x,y,z\le k$. Set $u=y-z$. Since $d$ is nonsquare, $u>0$. In both residue classes $y,z$ have opposite parity, as do $x,d$. From

<a id="eq-s12-5"></a>

$$
(x+y-z)^2-d=2(x-z)(y-z)\ge0 \tag{34}
$$

and $d>k^2$ we get $x+u\ge k+1$. Thus the point lies in the stated window. Exhausting the full window of Theorem 11 decides representability.

**Two useful moduli.** If $u\mid k+1$ with $1<u\le k+1$ odd, a single nonzero root $t\in[1,u-1]$ suffices. Of $x=k+1-t$ and $k+1-u+t$ both are roots in the interval of Theorem 11 and one has the required parity. For odd moduli near $k$ with $u\le k+1$, choose the correct parity among $t,u-t$. It suffices to avoid $[1,k-u]$. In particular, any nonzero root modulo the odd member of $k,k+1$ gives a representation.

### 12.1 Two low frequencies and the Chinese remainder theorem

Put $c_u=k+1-u/2$, let $r$ range over eligible roots modulo $2u$, including the parity condition, and set $\theta=\pi(r-c_u)/u$. Intersecting the open half-period

<a id="eq-s12-6"></a>

$$
c_u-u/2<x<c_u+u/2 \tag{35}
$$

with the integers gives the closed interval $[k-u+2,k]$. Thus a representative hits the window of Theorem 10 exactly when $\cos\theta>0$. The polynomial $P=(\cos\theta-1/4)(1+\cos\theta)$ is a sufficient test, and the lattice argument removes the original restriction $u\ge13$. Another choice is

<a id="eq-s12-7"></a>

$$
P_0=\cos\theta(1+\cos\theta)=\tfrac12+\cos\theta+\tfrac12\cos(2\theta). \tag{36}
$$

Termwise $P_0-P=(1+\cos\theta)/4\ge0$, and $P_0>0$ detects a hit by an individual root. With nonnegative weights, positivity of either sum suffices. Negative terms from other roots can cancel a hit.

For squarefree $d$ and odd $u=\prod q$, with the $q$ pairwise coprime prime powers, the Chinese remainder theorem gives an exact root sum. Choose $e\in\{0,1\}$ of parity opposite to $d$. At $q=p^a$ with $p\nmid d$, the full set is empty if there is no local root. Otherwise the local roots are $\pm t_q$, since there are at most two modulo $p$ and the derivative is a unit. If $p\mid d$, the only root for $a=1$ is zero and for $a\ge2$ there are none. For a nonempty set write $b_q$ for the inverse of $2u/q$ modulo $q$. Expanding by local factors gives, for $h=1,2$,

<a id="eq-s12-8"></a>

$$
\sum_r \cos(h\theta)=(-1)^{eh}\cos(\pi h c_u/u)
 \prod_{q:\,p\nmid d}2\cos(2\pi h b_qt_q/q). \tag{37}
$$

The first sign comes from the coordinate modulo 2 and is retained also for even squarefree $d$.

There is also a gap criterion. On the circle of length $2u$, reversing a local sign gives a fixed even step. Orient the signs so that the short arcs have lengths $a_i$ in $(0,u)$. Up to translation the roots are their subset sums. If $\sum_i a_i>u$, take the shortest prefix whose sum exceeds $u$. Its sum $S<2u$. The increasing partial sums from zero to $S$ have gaps smaller than $u$, including the closing gap $2u-S$, which is also smaller than $u$. Every open half-period thus contains a root. If the total is at most $u$, the subset sums lie in a closed half-period and a suitably placed open half-period can be empty. The actual center determined by $k$ can still give a hit. Lean verifies the two-factor sufficient condition as `four_root_window`.

For example, take $u=15$. If $d\equiv1,4\pmod{15}$, then both 3 and 5 have two nonzero roots. Flipping their signs gives short arcs of relative lengths $1/3$ and at least $1/5$, totaling more than $1/2$. Hence there is a hit for every $k\ge30$ independently of the center. Lean also checks this by an exhaustive table modulo 30. Squarefreeness of $d$ is unnecessary here.

### 12.2 Pointwise experiments

The local script `python3 window_scan.py 200000` enumerates all 40,382 squarefree integers $676\le d\le200000$ satisfying $d-k^2\equiv2\pmod4$. Each $d$ is counted once. The frequency test uses all odd $13\le u\le k/2$ with unit root weights. Root counts and hits use integer arithmetic. When there is no hit, the full geometric window and direct enumeration of $(x,y)$ give independent checks. Trigonometric sums use double precision with zero tolerance $10^{-10}(1+\#\text{roots})$.

| Outcome in tested range | Sum $P$ | Sum $P_0$ | Count |
| --- | --- | --- | --- |
| Hit | Positive | Positive | 39955 |
| Hit | Negative | Positive | 269 |
| Hit | Negative | Negative | 28 |
| Roots, no hit, represented elsewhere | Negative | Negative | 44 |
| Roots, no hit, unrepresented | Negative | Negative | 19 |
| No roots, represented elsewhere | 0 | 0 | 55 |
| No roots, unrepresented | 0 | 0 | 12 |

The table gives the contributions of the first two harmonics alongside the constant term and the observed hit count. It includes the square multiple $271803=3\cdot301^2$. The certificate for $443$ uses 7, outside the tested range.

| $d$ | Roots | Constant term | First harmonic | Second harmonic | Hits |
| --- | --- | --- | --- | --- | --- |
| 443 | 0 | 0 | 0 | 0 | 0 |
| 706 | 2 | 0.5 | −0.317855 | −0.502996 | 1 |
| 755 | 2 | 0.5 | −0.676829 | −0.502996 | 0 |
| 1419 | 4 | 1 | −1.815866 | 0.327515 | 1 |
| 271803 | 107 | 26.75 | 9.731740 | −0.272591 | 62 |
| 10000019 | 726 | 181.5 | −3.171258 | 10.821078 | 359 |

Even two independent sign choices can miss the window for a given modulus. For $u=21=3\cdot7$, the roots of the odd squarefree integer $d=5371$ modulo 42 are $4,10,32,38$. None has a representative in $[54,73]$. The roots for $d=5119$ are the same, but one has a representative in $[52,71]$, namely 52. The even squarefree integers $d=2746,2578$ both have roots $11,17,25,31$. The first has no hit and the second has one. The script checks both frequencies for these four cases independently by CRT multiplication and by direct enumeration. Fix $k\bmod42$ and $d\bmod84$ as in any one example, and move the interval between successive squares upwards. The roots modulo 21, the required parity and the phase of the center are all preserved. The squarefree sieve below, with modulus 84, supplies a squarefree integer in every sufficiently large such interval. Thus, for one modulus with two split prime factors, arbitrarily large squarefree integers can exhibit either four missed roots or a hit with a negative trigonometric sum.

### 12.3 Limitations of complementary moduli

**Theorem 12.** Fix an upper bound $U$ for small moduli and a width $H$ at the upper end. In each of the odd and even squarefree families there are infinitely many $d$ with $d-k^2\equiv2\pmod4$ having both properties below.

1. Every odd modulus $3\le u\le U$, every odd modulus $u\ge3$ with $k+1-H\le u\le k+1$, and every odd divisor of $k+1$ with $u>1$ has no square root of $d$.
2. An odd modulus outside these sets has a hit in the window of Theorem 10.

**Proof.** For odd $d$ take $b=2$, and for even $d$ take $b=3$. Choose $a$ with $b^a-H>2$. Include every odd prime up to $\max(3,U)$ in a finite set $S$. For each odd integer $b^a-j$ with $0\le j\le H$, also include one of its prime factors in $S$. Choose an odd prime $q>U$ outside $S$ and coprime to $b(b^a-2)$. Take infinitely many $m\ge a$ such that, for each prime in $S\cup\{q\}$ coprime to $b$, say $p$, we have $m\equiv a\pmod{p-1}$. Set $k=b^m-1$. By Fermat's little theorem, $k+1-j$ retains its parity and the chosen odd prime divisor. Divisibility persists directly when that divisor divides $b$. The integer $k+1$ has no odd divisor greater than one when $b=2$, and every nontrivial divisor is divisible by three when $b=3$.

Prescribe $d$ to be a nonzero quadratic nonresidue modulo each $p\in S$ and prescribe $d\equiv(b^a-2)^2\pmod q$, a nonzero residue. Impose $d\equiv3\pmod4$ in the odd case and $d\equiv2\pmod4$ in the even case. The Chinese remainder theorem gives one class modulo the fixed integer $L=4q\prod_{p\in S}p$. In each interval $(k^2,(k+1)^2)$ it contains $M=2k/L+O(1)$ candidate integers. For any $p^2$ with $p\nmid L$, at most $M/p^2+1$ candidates are divisible by that square, and only $p\le k+1$ can occur. By the prime-counting estimate of Section 4 and $\sum_{p\ge5}p^{-2}\le1/4$, at most $M/4+O(k/\log k)$ candidates are removed. Since $L$ is fixed, squarefree candidates remain for all sufficiently large parameters. For $p\mid L$ the prescribed conditions already exclude $p^2\mid d$. Each surviving $d$ satisfies the first assertion. Moreover, $x=k-1$ has the required parity and satisfies $x^2\equiv d\pmod q$. For sufficiently large $m$ we have $2q\le k$, and $x$ lies in the wide window for $q$. This proves the second assertion.

For example, with $U=9,H=3$, both $983=24^2+24^2-13^2$ and $1202=27^2+27^2-16^2$ admit hits at $u=11$, although all the indicated small moduli, upper-end moduli and aligned divisors are rootless. Theorem 12 rules out a shortcut of fixed width. In both examples the successful modulus lies between the two excluded ranges.

The Lean equivalence `statement_iff_window` identifies the main theorem with a geometric-window hit at every sufficiently large squarefree kernel left by Theorem 1. The Fourier expansion, the general subset-sum argument and the sieve in Theorem 12 are paper proofs.

## 13. Diagonal representations and prime discriminants

Squarefree kernels can be distinguished according to whether the two positive squares can be equal. This subproblem admits an exact congruence criterion. For primes, it leaves only the residue class three modulo eight to consider.

**Theorem 13.** Let $d>0$. If $r^2\equiv2\pmod d$ is soluble, there exist integers $a,b$ such that

<a id="eq-s13-1"></a>

$$
d=2b^2-a^2,\qquad a^2,b^2\le d . \tag{38}
$$

When $d$ is squarefree, the converse holds as well.

**Proof.** For a square $d=k^2$ take $a=b=k$. Otherwise set $k=\lfloor\sqrt d\rfloor$. The grid $0\le i,j\le k$ has $(k+1)^2>d$ points. Apply the pigeonhole principle to $(i,j)\mapsto i-rj\pmod d$. The difference $(a,b)$ of two distinct points satisfies

<a id="eq-s13-2"></a>

$$
|a|,|b|\le k,\qquad d\mid a^2-2b^2. \tag{39}
$$

Since $-2d<a^2-2b^2<d$, it suffices to exclude zero. If $a^2=2b^2$, then $a$ is even, and substitution shows that $b$ is even. Dividing both coordinates by two gives infinite descent unless both vanish, contrary to the choice of distinct points. Hence $a^2-2b^2=-d$, and the bounds on the difference vector also give the required square bounds.

Conversely, suppose $d=2b^2-a^2$ is squarefree. A prime dividing both $b,d$ would divide $a$ and hence its square would divide $d$. Thus $b$ is invertible modulo $d$, and $ab^{-1}$ is the desired root. For $d=1$ the congruence is automatic.

**Theorem 14.** Every prime congruent to seven modulo eight has the bounded diagonal representation of Theorem 13. Every prime outside the class three modulo eight has a bounded representation in the original problem.

**Proof.** Two further conclusions follow from the same grid argument. If $r^2\equiv-c\pmod d$ with $c=1$ or 2, then $d=A^2+cB^2$ has an integral solution. For a square take $B=0$. Otherwise the nonzero difference vector satisfies

<a id="eq-s13-3"></a>

$$
0<a^2+cb^2<(1+c)d,\qquad d\mid a^2+cb^2 . \tag{40}
$$

A quotient of one proves the assertion. The only remaining possibility is $c=2$ and quotient two. Then $a$ is even and $d=b^2+2(a/2)^2$.

Now take a prime $p\equiv7\pmod8$. Squares modulo eight are 0, 1 and 4. Checking the residues shows that neither $a^2+b^2$ nor $a^2+2b^2$ can be seven modulo eight. The preceding argument therefore excludes square roots modulo $p$ of $-1,-2$. Put $m=(p-1)/2$. On $[-m,m]$ send each nonnegative $i$ to $i^2\pmod p$ and each negative $i$ to $-i^2\pmod p$. Two distinct inputs in the same half cannot have the same square, since the prime $p$ would divide their difference or sum. A collision between nonzero inputs in opposite halves would give a square root of $-1$. Only zero maps to zero. Thus these $p$ values exhaust the classes modulo $p$. In particular 2 occurs, and since $-2$ has no square root, 2 has one. Apply Theorem 13. The corollary to Theorem 1 covers primes congruent to one modulo four, and $2=1^2+1^2-0^2$ covers the prime two.

The same argument explains the case of a prime $p\equiv3\pmod8$. Reduction modulo four excludes a sum of two squares, so $-1$ again has no square root. Reduction modulo eight excludes $2b^2-a^2=p$, so Theorem 13 excludes a square root of 2. The preceding enumeration now gives a square root of $-2$ and hence $p=a^2+2b^2$. Take $a,b\ge0$. If $2a\le b$, the identity

<a id="eq-s13-4"></a>

$$
p=(a+b)^2+(a-b)^2-a^2 \tag{41}
$$

gives a bounded representation, since $(a+b)^2\le a^2+2b^2$ is equivalent to $2a\le b$ when $b>0$. For $443=21^2+2\cdot1^2$ the larger square would be $22^2>443$. Section 11 gives $443=12^2+18^2-5^2$.

**Theorem 15.** The positive integers admitting bounded diagonal representations are closed under multiplication.

**Proof.** Every solution of $n=2y^2-z^2>0$ can be reduced to a bounded one. First take absolute values. If $y^2\le n$, then $z^2=2y^2-n\le n$ and the solution is bounded. Otherwise $y<z<2y$. Replace the pair by

<a id="eq-s13-5"></a>

$$
(y',z')=(|3y-2z|,|3z-4y|) \tag{42}
$$

which preserves $2y'^2-z'^2=n$ and satisfies $y'<y$. Strict descent of a nonnegative integer terminates at a bounded solution. Now suppose $m=2v^2-w^2$ and put $A=zw+2yv,\ B=zv+yw$. Direct expansion gives

<a id="eq-s13-6"></a>

$$
nm=A^2-2B^2=2(A+B)^2-(A+2B)^2 . \tag{43}
$$

and reduction gives the bound. For example, $7\cdot23\cdot31=4991=2\cdot50^2-3^2$.

**A limitation for composite integers.** Let $k=294t+15$ and $n=k^2+6$ for integers $t\ge0$. Each $n$ is seven modulo eight, and

<a id="eq-s13-7"></a>

$$
n=(k-1)^2+(42t+6)^2-(42t-1)^2 \tag{44}
$$

is a bounded representation. On the other hand, $n\equiv6\pmod9$ and $n\equiv35\pmod{49}$. A representation by $a^2+b^2$ or $2b^2-a^2$ would force both coordinates to be divisible by three upon reduction modulo three, contradicting the residue modulo nine. A representation by $a^2+2b^2$ would force both coordinates to be divisible by seven because $-2$ is a quadratic nonresidue modulo seven. This contradicts the residue modulo 49. The first term $231=3\cdot7\cdot11=14^2+6^2-1^2$ is already squarefree.

Infinitely many terms of this sequence are squarefree. For $1\le t\le T$, none of the squares of 2, 3 and 7 divides $n$. For every other prime $p$, the substitution $k=294t+15$ is invertible modulo $p^2$. The polynomial $k^2+6$ has at most two roots modulo $p$, and its derivative $2k$ is invertible at each root. Hence the number of parameters to discard is at most

<a id="eq-s13-8"></a>

$$
\sum_{5\le p\le294T+16}2(T/p^2+1)\le T/2+2\pi(294T+16). \tag{45}
$$

By the elementary prime-counting bound of Section 4 this is $T/2+o(T)$. Thus arbitrarily large difficult squarefree kernels can evade all three binary forms simultaneously.

**Formal verification of the binary constructions.** `diagonal_of_root_two` and `squarefree_diagonal_iff` check Theorem 13 and its converse. `prime_seven_mod_eight` and `primes_outside_three` check Theorem 14. `prime_three_mod_eight` and `binary_sector` supply the binary decomposition and its sector for primes congruent to three modulo eight. `bounded_diagonal_mul` checks Theorem 15. `mixed_square_interval` checks the explicit representations and the exclusion of all three binary forms. The count of squarefree parameters is proved on paper. Section 17 supplies an existence argument for each remaining prime or mixed squarefree kernel.

## 14. Bounded points from binary decompositions

**Theorem 16.** Suppose $b,c\ge0$, $d=a^2+2b^2$ and $a^2=2c^2-e^2$. Then

<a id="eq-s14-1"></a>

$$
d=(c+b)^2+(c-b)^2-e^2 . \tag{46}
$$

All three squares are at most $d$ if and only if $|c-b|\ge |e|$.

**Proof.** Expansion gives the identity. The bound $(c+b)^2\le d$ on the larger positive square is equivalent to $e^2\le(c-b)^2$. Since $(c-b)^2\le(c+b)^2$, the same condition gives the other two bounds.

Factors of $a$ produce certificates. If $a=qt$ with $t\ge0$ and $q^2=2s^2-h^2$ with $s,h\ge0$, take $(c,e)=(st,ht)$. The two admissible ranges are $b\le(s-h)t$ and $b\ge(s+h)t$. For example, $(q,s,h)=(7,5,1)$ gives $7b\le4a$ or $7b\ge6a$. With $a=49,b=15$ we have $d=2851$ and obtain $(x,y,z)=(50,20,7)$. Trial division by the primes up to 53 proves that 2851 is a prime congruent to three modulo eight.

A sequence of potential factors can be generated in advance. Start from $(q,s)=(1,1)$ and iterate $(3q+4s,2q+3s)$. The identity $(3q+4s)^2-2(2q+3s)^2=q^2-2s^2$ gives $(7,5),(41,29),(239,169),\ldots$, all with $h=1$. Whenever $q\mid a$, the ratios left uncovered by this certificate form the interval $((s-1)/q,(s+1)/q)$ of width $2/q$, whose midpoint tends to $1/\sqrt2$. There is no guarantee here that a given $a$ has a large factor of this kind. The infinite squarefree family in Section 13 for which even the decomposition $a^2+2b^2$ fails also requires another argument.

## 15. All primitive indefinite forms and an oriented open set

Fix squarefree $d\equiv2,3\pmod4$. By definition $4d$ is a positive fundamental discriminant. Every integral quadratic form of discriminant $4d$ can be written as

<a id="eq-s15-1"></a>

$$
F(U,V)=AU^2+2YUV+CV^2,\qquad Y^2-AC=d . \tag{47}
$$

Every such form is primitive. An odd prime dividing all its coefficients would have its square dividing $d$, and if $A,C$ were both even, then $d\equiv Y^2\pmod4$. We include all classes, genera and parities of the diagonal coefficients.

### 15.1 Orbits and integral bases

In the upper half-plane $\mathbb H$ the oriented geodesic of $F$ lies on

<a id="eq-s15-2"></a>

$$
A|z|^2+2Y\operatorname{Re}z+C=0 . \tag{48}
$$

Since $d$ is nonsquare, $A\ne0$. The semicircle has center $-Y/A$ and radius $\sqrt d/|A|$. Orient it from $(-Y-\sqrt d)/A$ to $(-Y+\sqrt d)/A$. Replacing the form by $-F$ reverses the orientation. For $g=\left(\begin{smallmatrix}a&b\\c&e\end{smallmatrix}\right)\in\mathrm{SL}_2(\mathbb Z)$ the change from $F$ to $F(aU+bV,cU+eV)$ sends the geodesic to its image under $g^{-1}$. For the underlying semicircle, substitute $g z$ in the equation and multiply by $|cz+e|^2$. To check the orientation, given $T^2-dv^2=1,\ T,v>0$ consider the matrix

<a id="eq-s15-3"></a>

$$
\begin{pmatrix}T-Yv&-Cv\\Av&T+Yv\end{pmatrix} \tag{49}
$$

Its eigenvalue on the terminal eigenline is $T+v\sqrt d>1$, so the terminal point is attracting. The change of basis acts by $g^{-1}(\cdot)g$, as direct multiplication of the traceless part shows. Thus changing the integral basis preserves the oriented orbit in $X=\mathrm{PSL}_2(\mathbb Z)\backslash T^1\mathbb H$.

To obtain a positive Pell solution, approximate $\sqrt d$ by rationals. For each integer $Q\ge1$, distribute the fractional parts of $j\sqrt d$, for $0\le j\le Q$, among $Q$ equal intervals. This gives $1\le q\le Q$ and $|p-q\sqrt d|\le1/Q$. Irrationality of $\sqrt d$ makes the resulting $q$ unbounded. The nonzero integers $p^2-dq^2$ have absolute value at most $2\sqrt d+1$. By the infinite pigeonhole principle choose two distinct positive elements $p_i+q_i\sqrt d$ of the same norm $m$ whose corresponding coordinates agree modulo $|m|$. Dividing the larger by the smaller gives an element $T+v\sqrt d>1$ of norm one. Multiplying by the conjugate of the denominator and dividing by $m$ shows that its two coefficients are integers. The matrix above therefore gives a closed orbit of translation length $2\log(T+v\sqrt d)$. Indeed, conjugation to the axis from zero to infinity gives a dilation in height by $(T+v\sqrt d)^2$. Count each orbit once with its least period. A least positive period exists because bounded translation length permits only finitely many integral traces.

Each axis has a representative passing through $|\operatorname{Re}z|\le1/2,\ |z|\ge1$. For a point on the axis, first maximize the imaginary part in its modular orbit by minimizing, over coprime $c,e$, the quantity $|cz+e|>0$. Then translate horizontally by an integer. If $|z|<1$, inversion would increase the imaginary part once more. In this region $y=\operatorname{Im}z\ge\sqrt3/2$. The radius gives $|A|\le\sqrt d/y$, the semicircle equation gives $|Y+A\operatorname{Re}z|\le\sqrt d$, and $AC=Y^2-d$ bounds $C$. Thus only finitely many oriented orbits occur for each discriminant. Write $\ell_d$ for the sum of their least periods. Summing arclength along the orbits and dividing by $\ell_d$ defines the probability measure $\mu_d$, with each orbit weighted by its length.

### 15.2 An open set certified by integer inequalities

Set $M=100000$ and take the two disjoint open intervals

<a id="eq-s15-4"></a>

$$
I_-=(-364576,-364575)/M,\qquad I_+=(164575,164576)/M. \tag{50}
$$

In $T^1\mathbb H$ take the unit tangent vectors with initial endpoint in $I_-$, terminal endpoint in $I_+$ and current point at hyperbolic arclength less than $1/10$ from the apex. Denote their image by $U\subset X$. The endpoints and arclength along the axis are continuous local coordinates, since the center and radius are the half-sum and half-difference of the endpoints. The set is open. Its closure is compact because the endpoints are bounded and separated and the arclength is bounded. The form $(1,1,-6)$ has endpoints $-1\pm\sqrt7$ in the prescribed intervals and its apex satisfies the arclength condition. Thus $U$ is nonempty and has positive Liouville volume.

**Theorem 17.** For each such $d$, we have $\mu_d(U)>0$ if and only if there is an integral form $(A,Y,C)$ with $Y^2-AC=d$ and $A>0$ such that the values of $F(n,M)$ at

<a id="eq-s15-5"></a>

$$
n=-364576,-364575,164575,164576 \tag{51}
$$

have respective signs $+,-,-,+$. Every such hit gives a bounded representation.

**Proof.** The sign conditions put one root of the upward-opening quadratic in each interval. Its oriented axis runs from left to right, and the apex supplies a hit. Conversely, lift a hit in the quotient to a tangent vector in the open set upstairs. The lifted orbit differs by an integral change of basis, so its coefficients are integral. The order of the oriented endpoints ensures $A>0$. Continuity of the flow gives a positive interval of arclength whenever an orbit meets the open set, proving the equivalence with positive mass.

To verify the coordinate bounds, the sum and product of the roots are $-2Y/A$ and $C/A$. The rational endpoints imply $|Y-A|\le A/1000,\ |C+6A|\le A/1000$. For the product estimate, for instance, the intervals have width $10^{-5}$ and the roots have absolute values less than four and two. Apply Theorem 7 of Section 10 at scale $A$. Lean obtains the same bounds by eliminating variables in four integral linear inequalities. The three bases in Theorem 7 cover all parities, so the full modular quotient suffices.

### 15.3 Cusp mass for the packet and escape for one orbit

Denote the image in the quotient of the standard cusp of height $y>H>1$ by $\mathcal C_H$. Its lifts are disjoint cusp neighborhoods. Within the standard component only integral translations identify points, since a matrix with lower-left entry $c\ne0$ satisfies $\operatorname{Im}(gz)=y/|cz+e|^2\le1/y$. Put

<a id="eq-s15-6"></a>

$$
\rho_d(A)=\#\{r\bmod A:r^2\equiv d\pmod A\}. \tag{52}
$$

For the full set of oriented orbits we have the exact formula

<a id="eq-s15-7"></a>

$$
\ell_d\,\mu_d(\mathcal C_H)
 =4\sum_{1\le A<\sqrt d/H}\rho_d(A)\,
       \operatorname{arcosh}\!\left(\frac{\sqrt d}{AH}\right). \tag{53}
$$

Indeed, each rightward arc in the standard cusp is determined by $A>0$ and $Y\bmod A$, with $C=(Y^2-d)/A$. An integral translation changes $Y$ by a multiple of $A$. The radius is $R=\sqrt d/A$. At hyperbolic arclength $s$ from the apex the height is $R/\cosh s$, as follows from the parametrization $(x_0+R\tanh s,R/\cosh s)$. Hence the arc has length $2\operatorname{arcosh}(R/H)$. Negating the form pairs the leftward and rightward arcs. A lifted tangent vector, its orientation and the discriminant determine the form uniquely. Only integral translations identify arcs within the same cusp lift, and no nonzero translation fixes a semicircle. Thus the count uses each arc exactly once per least period.

By squarefreeness the root count at an odd prime power is at most two, including primes dividing $d$, by the local root calculation in Section 12.1. At two there is one root modulo two and none modulo four. Hence $\rho_d(A)\le\tau(A)$, where $\tau$ counts divisors. Put $B=\sqrt d/H\ge1$. By $\sum_{A\le x}\tau(A)\le x(1+\log x)$ and $\operatorname{arcosh}(B/A)\le\log(2B/A)$, partial summation bounds the right side by $O(B\log(2B))$. For the term $\log(B/A)$, integrate $\int_1^B(\sum_{A\le t}\tau(A))\,dt/t$. This bounds unnormalized arclength. Escape proportions for a fixed $H$ and large $d$ also involve the denominator $\ell_d$.

**Complete escape for a principal orbit.** Take $d=k^2+2$ and let $k\to\infty$ along the infinite squarefree subsequence constructed in Section 11. The period of the principal form $(1,0,-d)$ is at most

<a id="eq-s15-8"></a>

$$
2\log(k^2+1+k\sqrt d)=4\log k+O(1). \tag{54}
$$

There is a cusp arc with $A=1$. Changing basis by the columns $(k,1),(-1,0)$ gives another arc on the same orbit with $A=-2$. Their horizontal velocities in the standard component have opposite signs, so no integral translation identifies them. For fixed $H>1$ their total length in the cusp is

<a id="eq-s15-9"></a>

$$
2\operatorname{arcosh}(\sqrt d/H)
 +2\operatorname{arcosh}(\sqrt d/(2H))
 =4\log k+O_H(1). \tag{55}
$$

Consequently the normalized mass of this single orbit tends to one in every fixed cusp neighborhood. The measures on these individual closed orbits thus escape to the cusp.

### 15.4 The distribution statement required by this approach

For the fixed $U$, the qualitative input would be that every sufficiently large remaining fundamental discriminant $4d$ satisfies $\mu_d(U)>0$. For a limiting-measure contradiction, it would suffice that every bad subsequence have a vague limit point of positive mass on $U$. A nonnegative continuous function compactly supported in $U$ with positive integral against that limit would contradict vanishing along the subsequence. Equidistribution of the packets towards Liouville probability measure would imply the desired conclusion.

Along a subsequence the normalized mass may escape to the cusp, or a nonzero invariant limit may be supported outside $U$. For example, the closed packet of discriminant eight gives a compactly supported invariant probability measure, yet $d=2$ cannot satisfy the four sign tests. They force $A\ge1,C\le-5A$ and hence $Y^2-AC\ge5$. The cusp formula retains only radii and root counts, whereas $U$ also restricts the centers. Estimates averaged over discriminants can allow a sparse exceptional subsequence.

For the intersection problem one can eliminate the zero limit by changing the normalization. Set $K_H=X\setminus\mathcal C_H$. For $H>1$ this set is compact, since the standard region is truncated in height and the direction fiber is a circle. Each periodic orbit spends positive arclength in $K_H$. Indeed, the intersection of any lifted axis with each lifted cusp component is connected, so successive arcs lie in different components. Move the first component to $y>H$. All other components lie below $1/H$ because a nontranslation satisfies $\operatorname{Im}(gz)\le1/\operatorname{Im}(z)$. Every connecting curve satisfies $ds\ge |dy|/y$. Thus at least $2\log H$ of arclength between successive visits lies in $K_H$. This includes the gap across a period, since a hyperbolic stabilizer of the axis cannot fix a rational cusp. An orbit avoiding the cusp stays entirely in $K_H$.

Take $H=4$. The closure of $U$ is contained in the interior of $K_4$. Heights in the specified lift lie between $2$ and $3$, and those in other nontranslation lifts are below $1/2$. Consequently

<a id="eq-s15-10"></a>

$$
\nu_d=\frac{\mu_d|_{K_4}}{\mu_d(K_4)} \tag{56}
$$

is a probability measure on a compact space, and $\nu_d(U)>0$ is equivalent to $\mu_d(U)>0$. Uniformly positive mass stays away from the truncation boundary. Each visit to $\mathcal C_2$ spends at most $2\operatorname{arcosh}2$ at heights between two and four. For apex height $R\le4$ this follows from the arc formula, and for $R>4$ the difference $\operatorname{arcosh}(R/2)-\operatorname{arcosh}(R/4)$ decreases with $R$. At least $2\log 2$ is spent in $K_2$ between visits. Summing over each period gives

<a id="eq-s15-11"></a>

$$
\nu_d(K_2)\ \ge\ \frac{\log 2}{\log 2+\operatorname{arcosh}2}>0 . \tag{57}
$$

Thus any weak limit of the locally normalized measures gives positive mass to $K_2$ by the closed-set inequality for weak convergence. To deduce a hit in $U\subset K_4$ one would also need to locate mass inside $U$.

**Formalization.** Lean checks the identity, exact bounds, divisor certificates and Pell recurrence of Section 14. In Section 15, `fundamental_form_primitive`, `integral_basis_discriminant`, `axis_signs_to_patch` and `statement_of_packet_crossing` verify primitivity, the integral change of basis, the four-point certificate and the conditional implication to Statement. The geodesic correspondence, arclength formula and escape estimates are proved above on paper.

## 16. From two continued-fraction digits to a bounded representation

**Theorem 18 (a wide interval for the roots).** Suppose the integral form $F(X,Y)=AX^2+2BXY+CY^2$ satisfies $B^2-AC=d$ and $A>0$ and has roots $l<0$ and $3/2<r<5/3$. Then $d$ has a bounded representation.

**Proof.** For a nonzero vector $(m,n)$ with $n\ne0$, the sign of $F(m,n)$ depends on whether the slope $m/n$ lies in $(l,r)$. The sign at infinite slope is positive. The table gives the slopes in the order of the indicated vectors.

| Parity of diagonal coefficients | Basis columns $p,q$ | Slopes of $p,q$ | Slopes of $p+q,p-q$ |
| --- | --- | --- | --- |
| $A$ odd, $C$ even | $(1,0),(1,1)$ | $\infty,1$ | $2,0$ |
| $A$ even | $(2,1),(1,1)$ | $2,1$ | $3/2,\infty$ |
| $A,C$ both odd | $(3,2),(-2,-1)$ | $3/2,2$ | $1,5/3$ |

Each basis has determinant one. Write $A',B',C'$ for the transformed coefficients. The third column gives $A'C'<0$ and the fourth gives $(A'+C'+2B')(A'+C'-2B')<0$. Modulo two we have $F(m,n)\equiv Am+Cn$. Substitution in each row gives $A'\equiv C'\pmod 2$, so $x=(A'-C')/2,\ y=B',\ z=(A'+C')/2$ are integers. The discriminant identity gives $x^2+y^2-z^2=d$. The two sign checks give $z^2<x^2$ and $z^2<y^2$, so all three squares are strictly below $d$. In coefficient form the hypotheses are precisely $A>0,C<0,F(3,2)<0<F(5,3)$.

### 16.1 Reduced forms and two digits

Let $d>0$ be nonsquare. Write a reduced form as

<a id="eq-s16-1"></a>

$$
F(X,Y)=AX^2-2PXY-QY^2,\qquad A,Q>0,\quad P^2+AQ=d,\quad |A-Q|<2P . \tag{58}
$$

These conditions are equivalent to $\alpha=(P-\sqrt d)/A\in(-1,0)$ and $\beta=(P+\sqrt d)/A>1$, as one sees from $F(-1,1)>0>F(1,1)$. Put $h=\lfloor\beta\rfloor$. The next complete quotient is $1/(\beta-h)$. Applying the same transformation to the other root keeps it in $(-1,0)$. The new form is $-F(hX+Y,X)$ and the new triple is

<a id="eq-s16-2"></a>

$$
(A',P',Q')=(Q+2hP-h^2A,\ hA-P,\ A). \tag{59}
$$

The change of basis has determinant $-1$. Negation preserves the discriminant, and both operations preserve primitivity. To recover the preceding roots uniquely, put $g=\lfloor-1/\alpha\rfloor$ and take $g+1/\alpha$ and $g+1/\beta$. Since $-1/\alpha>1$ is irrational, this gives the unique reduced predecessor. There are finitely many states because $0<P<\sqrt d$ and $A\mid d-P^2$. Thus the transformation permutes a finite set.

This enumeration covers all form classes. Start with any form of the given discriminant, take continued-fraction steps on one real root and apply the same transformations to the other. If the $n$th convergent is $p_n/q_n$, the transformed value of the other root $\gamma$ is

<a id="eq-s16-3"></a>

$$
-\frac{p_{n-1}-\gamma q_{n-1}}{p_n-\gamma q_n}. \tag{60}
$$

The numerator and denominator inside the ratio eventually have the same sign because the convergents tend to the chosen root, which differs from $\gamma$. Indeed, consecutive convergents bracket the root, have determinant of absolute value one and have denominators tending to infinity by $q_{n+1}=a_{n+1}q_n+q_{n-1}$. Once the other root is negative, one more step places it in $(-1,0)$. Negate the form if necessary to make its leading coefficient positive. All basis changes belong to $\mathrm{GL}_2(\mathbb Z)$. Enumeration of all reduced coefficients retains both orientations and every possible integral certificate.

If $\beta=[a_0;a_1,a_2,\ldots]$ with $a_1=a_2=1$, write $w=[a_3;a_4,\ldots]>1$. Then $\beta-a_0=(w+1)/(2w+1)\in(1/2,2/3)$. Translating both roots using $F(X+(a_0-1)Y,Y)$ puts the right root in the interval of Theorem 18 and leaves the left root negative. Thus adjacent ones anywhere in a cycle suffice, including across the end of the cycle.

Alternatively, sample at the first of the two ones. The reduced right root then satisfies $3/2<\beta<2$, and conversely this inequality forces its first two digits to be ones. Equivalently, the following two integer inequalities hold simultaneously:

<a id="eq-s16-4"></a>

$$
4A-4P-Q>0,\qquad 4Q+12P-9A>0 . \tag{61}
$$

The first says that the present form is positive at $(2,1)$. The second says that the next form is positive at the same point. Together they define the decidable existence condition $\mathrm{TwoOnes}(d)$.

### 16.2 Arithmetic consequences of missing the window

**Theorem 19 (the parity criterion).** For nonsquare $d\equiv2,3\pmod4$, a bounded representation exists if and only if some reduced state has both $A,Q$ odd.

**Proof.** If $A,Q$ are odd, take $(x,y,z)=(P,(A+Q)/2,(A-Q)/2)$. The reduction inequality gives $z^2<P^2$, and $AQ>0$ gives $z^2<y^2$. Conversely, Theorem 2 gives $u,v,P$ with $u+v\le2\lfloor\sqrt d\rfloor$. Since $d$ is nonsquare, $uv>0$. If the two factors were both even, we would have $d\equiv P^2\pmod4$, which is impossible. Take $A=u,Q=v$. From $(u+v)^2<4d$ subtract $4uv$ to obtain $(u-v)^2<4P^2$, the required reduction inequality.

More generally, if there is no bounded representation, $A,Q$ have opposite parity at every reduced state. If $A,Q$ were both even, then $d=P^2+AQ\equiv P^2\pmod4$. Since $Q'=A$, the leading coefficients alternate in parity around each cycle. Moreover, $A'\equiv Q-hA\pmod2$ implies that an odd digit $h$ occurs only where $A$ is even. An odd period length or two odd digits in positions of opposite parity therefore suffices for a representation. These restrictions concern absence of a representation. A cycle missing only the word $11$ can violate them.

If every cycle misses the word, a different exact restriction holds. For every integer $1\le P<\sqrt d$, the integer $d-P^2$ has no positive divisor $A$ in

<a id="eq-divisor-window"></a>

$$
\max\!\left(\sqrt d-P,\frac{\sqrt d+P}{2}\right)
 < A < \frac{2(\sqrt d+P)}3 . \tag{62}
$$

Conversely a hit in this divisor interval for some $P$ gives $Q=(d-P^2)/A$ and yields the word $11$. Solve $-1<\alpha<0$ and $3/2<\beta<2$ for $A$ to obtain this interval. Nonemptiness requires $5P>\sqrt d$. Lean uses equivalent comparisons of integer squares to eliminate square roots.

### 16.3 Pointwise hits from three fixed split primes

**Theorem 20.** Fix three distinct odd primes $p,r,q$. There exists a threshold $D$ depending only on them such that every nonsquare positive integer $d>D$ that is a nonzero quadratic residue at all three primes satisfies $\mathrm{TwoOnes}(d)$. The integer $d$ may have square factors.

We first prove a scaled integer lemma. Let $A=qt$ with $t>0,\ q\nmid t$. Suppose there is a square root modulo $t$ and two distinct roots modulo $q$, denoted by $\pm c$. If

<a id="eq-split-scale"></a>

$$
A<\sqrt d<A+t/2, \tag{63}
$$

then $\mathrm{TwoOnes}(d)$ holds. Combine the same root modulo $t$ with each of $\pm c$ to obtain distinct roots modulo $A$. Take representatives in $[-A/2,A/2]$. Since they agree modulo $t$ they cannot both lie in $(-t/2,t/2)$, where their difference would have to vanish. The greater absolute value $u$ satisfies $t/2\le u\le A/2$. Set $P=A-u$. Then $P^2\equiv u^2\equiv d\pmod A$. From $A/2\le P\le A-t/2$ and [(63)](#eq-split-scale) we obtain

<a id="eq-s16-7"></a>

$$
\sqrt d<A+P,\qquad 3A/2<\sqrt d+P<2A,\qquad 0<P<\sqrt d . \tag{64}
$$

which proves [(62)](#eq-divisor-window).

Now put $t=p^i r^j$. Every such modulus admits a root. For an odd prime $p$, lift a unit root $b$ modulo $p^n$ in the form $b+k p^n$ to modulus $p^{n+1}$. For $n\ge1$ one need only solve $2bk\equiv(d-b^2)/p^n\pmod p$, and $2b$ is invertible. Apply the same argument at $r$ and combine by the Chinese remainder theorem.

Such a $t$ can be chosen to satisfy [(63)](#eq-split-scale) at every sufficiently large scale. Put $\lambda=1+1/(2q)$. There exist integers supported only at $p,r$, say $V<U$, with $1<U/V<\lambda$. To see this, place the numbers $p^i/r^{\lfloor i\log_r p\rfloor}$ in a finite partition of $[1,r)$ into intervals shorter than $1/(2q)$. The values for distinct $i$ are distinct by unique factorization. The ratio of two values in the same interval, taken in decreasing order, lies between one and $\lambda$. Clearing denominators gives $U,V$. Choose $J$ with $(U/V)^J\ge p$. For each integer $s\ge0$ form the row

<a id="eq-s16-8"></a>

$$
p^s V^{J-j}U^j,\qquad 0\le j\le J . \tag{65}
$$

Adjacent terms have ratio $U/V$ and the last term reaches at least the start of the next row. For any $X\ge V^J$ take a row whose first term is $\le X$ and whose successor starts $>X$. It contains a term with $t\le X<(U/V)t$. Put $X=\sqrt d/q$. Irrationality gives $t<X$, proving [(63)](#eq-split-scale) and the theorem.

**Corollary.** Among positive integers, the nonsquares lacking a $11$ certificate have natural density zero. Fix $m\ge3$ distinct odd primes and take the maximum of the thresholds of Theorem 20 over all triples. An integer above this threshold that misses $11$ is a nonzero square at at most two chosen primes. Modulo the product of the $m$ primes the local conditions are independent, and the success proportion at each prime is $(p-1)/(2p)\ge1/3$. The proportion with successes confined to at most two places is bounded by $\sum_{j=0}^2\binom mj(2/3)^{m-j}$, which tends to zero as $m\to\infty$.

**Uniformity of the threshold.** For a given integer $B\ge3$ there is an explicit common bound when all three primes are $\le B$. Partition $[1,r)$ into half-open intervals of width $1/(2q)$. Taking $0\le i\le2qr$ forces a collision. On clearing denominators we have $U,V\le p^{4qr}\le W=B^{4B^2}$. Since $U\ge V+1$, the choice $J=pV$ gives $(U/V)^J\ge1+J/V>p$ by the binomial theorem. Thus for $d>(B W^{BW})^2$ the word occurs whenever three suitable primes exist below or at $B$.

Another interval works independently of small split primes. Write $k=\lfloor\sqrt d\rfloor\ge1$ and $t=d-k^2>0$. The reduced state $(A,P,Q)=(t,k,1)$ exhibits the word precisely when $4k+1<4t$ and $9t<12k+4$, equivalently

<a id="eq-s16-9"></a>

$$
1/2<\sqrt d-k<2/3 . \tag{66}
$$

Any reduced state with $Q=1$ must satisfy $P^2<d<(P+1)^2$, so $P=k$ is unique here.

To examine the limitations of the small-prime condition, fix $B\ge100$, put $M=4\prod_{3\le p\le B}p$ with the product over primes, and set $K=M^2$. Choose a class modulo $M$ congruent to three modulo four and to a nonresidue at each indicated odd prime. In $[K,2K)$ take all odd integers $k$. Consider the two families of open intervals separately.

<a id="eq-s16-10"></a>

$$
((k+1/2)^2,(k+2/3)^2),\qquad
 ((k+1/8)^2,(k+3/8)^2). \tag{67}
$$

Each interval has length at least $K/3$. Within either family the intervals are pairwise disjoint, so each family contains at least $K^2/(6M)-K/2$ integers of the specified class. All are less than $(2K+1)^2\le5K^2$. Every nonsquarefree candidate has some $p>B$ with $p^2\mid d$. Counting modulo $Mp^2$ bounds the number to discard by

<a id="eq-s16-11"></a>

$$
(5K^2/M)\sum_{n>B}n^{-2}+(2K+1)
 \le 5K^2/(MB)+2K+1 . \tag{68}
$$

This is smaller than the preceding lower bound. Both ranges therefore contain difficult squarefree parameters that are nonresidues at every odd prime up to $B$. The first range has a hit with $Q=1$. In the second range the unique candidate with $Q=1$ misses the word.

### 16.4 Enumeration of reduced cycles

For $2\le d\le10000$ and each squarefree $d\equiv2,3\pmod4$, take successively $1\le P\le\lfloor\sqrt d\rfloor$, enumerate the positive divisors of $d-P^2$ as $A$ and retain $|A-Q|<2P$. Section 15 implies primitivity. At each state compute $h=(\lfloor\sqrt d\rfloor+P)\mathbin{\mathrm{div}} A$ and the next state. Verify that the map is a permutation and traverse every cycle, checking adjacent digits across its boundary as well. Each row assigns $d$ to the first applicable column from the left. The second row restricts the count to the residue class missed by Theorem 1. For each $d$ missing the word, independently enumerate $0\le x\le y\le\lfloor\sqrt d\rfloor$ and test whether $x^2+y^2-d$ is a nonnegative square. The answers agree individually with the parity criterion.

| Parameter range | Contains 11 | Odd cycle or odd digits in opposite parities | Other bounded representation | No bounded representation |
| --- | --- | --- | --- | --- |
| All 4,057 parameters | 3855 | 102 | 27 | 73 |
| $d-\lfloor\sqrt d\rfloor^2\equiv2\pmod4$ (2,021 parameters) | 1875 | 59 | 14 | 73 |

For $d=70$ all cycles, up to rotation, are $(1,2,1,2,16,2)$ and $(2,5,8,5)$. Both miss the word, although $70=5^2+7^2-2^2$. The integer $6683=44^2+74^2-27^2$ also misses the word. Each of these exclusions has a separate finite Lean proof. The example $9443=48^2+90^2-31^2$ misses the word but is detected by odd digits of opposite position parity. The finite range includes unrepresented values such as $6563$.

In Lean, `three_split_primes_word` proves Theorem 20 with a threshold depending on the three primes. The density corollary, the common bound in terms of $B$, and the interval count are deductions on paper. The script `cf_scan.py` reproduces the table.

## 17. Pointwise hits from upper and lower bounds for reduced states

Assume $d\equiv2,3\pmod4$ is squarefree and $d>1$. Let $R(d)$ count all reduced triples of Section 16, each distinct triple once. Normalize the integral coefficients by $\sqrt d$, then cover the endpoint parameters with squares of side $d^{-1/4}$.

### 17.1 Covering numbers for a forbidden word

Let $K\subset(0,1)$ consist of the irrational regular continued fractions $[0;b_1,b_2,\ldots]$ without adjacent ones. There is an absolute $1/2<s<1$ such that for every $0<e<1$ at most $O(e^{-s})$ intervals of length $e$ suffice to cover $K$.

The one-digit maps are $f_b(t)=1/(b+t)$ on $[0,1]$. To a word $w$ associate its composition $f_w$, image interval $I_w$, length $l_w$ and maximum absolute derivative $D_w$. The matrix of the composition has determinant $\pm1$ and denominator $q+q't$ with $0\le q'\le q$. The maximum-to-minimum derivative ratio is at most four, so $l_w\le D_w\le4l_w$. On appending two digits, the subinterval $I_{w11}$ occupies at least the proportion $|I_{11}|/4>0$ of its parent. Distinct words of equal length have disjoint interiors. The total length of the allowed words of length $2m$ is therefore at most $(1-|I_{11}|/4)^m$. Choose an even $L$ so that the allowed words of length $L$ satisfy $\sum D_w<1$. For any fixed $s_0\in(1/2,1)$ we have $D_w^{s_0}\le\prod_{b\in w} b^{-2s_0}$, summable at fixed word length. Dominated convergence gives $s\in(s_0,1)$ with $\sum_{|w|=L}D_w^s<1$ over allowed words. Split each prefix into blocks of length $L$ and a shorter tail. Multiplying the derivative bounds and summing the geometric series over all numbers of blocks yields $\sum_w l_w^s<\infty$ over allowed prefixes of all lengths.

One may take $s=255/256$ explicitly. A parent interval with denominators $q,q'$ has length $1/(q(q+q'))$. Appending two ones gives length $1/((2q+q')(3q+2q'))$. Since $0\le q'\le q$, the latter is at least the proportion $1/8$ of the former. Thus the allowed words of length 64 satisfy $\sum D_w\le4(7/8)^{32}<1/8$. Also $\sum D_w^{3/4}\le(\sum_{n\ge1}n^{-3/2})^{64}\le3^{64}$ by the integral bound for the tail. Hölder interpolation with weights $63/64,1/64$ gives $\sum D_w^{255/256}\le(1/8)^{63/64}3<1$.

Along each allowed infinite string take the last prefix with $l_w\ge e$, permitting the empty prefix. Denominators grow at least at the Fibonacci rate, so the stopping position exists. If the next digit $b$ satisfies $l_{wb}<e$, the bound $l_{wb}\ge l_w/(4b(b+1))$ gives $b\gg\sqrt{l_w/e}$. All such child intervals lie in $f_w([0,C\sqrt{e/l_w}])$, intersecting the parameter interval with $[0,1]$ if necessary. They can be covered by $O(1+\sqrt{l_w/e})$ intervals of length $e$. Summing over prefixes proves the assertion and includes arbitrarily large partial quotients.

For the two roots $\alpha,\beta$ of a reduced state put $x=1/\beta,\ y=-\alpha$. A complete-quotient step deletes the first digit of $x$, namely $h$, and replaces $y$ by $1/(h+y)$. By invertible periodicity in Section 16 the digits of $x,y$ read the same period forwards and backwards. Thus if the entire packet misses the word, every $(x,y)$ belongs to $K^2$. Solving for the sum and product of the roots gives

<a id="eq-s17-1"></a>

$$
\frac{(A,P,Q)}{\sqrt d}
 =\frac{(2x,1-xy,2y)}{1+xy}. \tag{69}
$$

This map is Lipschitz on the closed unit square. Take $e=d^{-1/4}$, cover by Cartesian products of the intervals above and assign each state in overlapping boxes to one of them. If the packet misses the word, the number of boxes satisfies $B\ll d^{s/2}$, and corresponding coefficients of states in one box differ by $O(d^{1/4})$.

### 17.2 Arithmetic multiplicity of ordered pairs in one box

Write a state as $M=\left(\begin{smallmatrix}P&Q\\A&-P\end{smallmatrix}\right)$. It satisfies $M^2=dI$ and has no rational eigenline. For another state $N$ put $m=\operatorname{tr}(MN)$. For two states in one box,

<a id="eq-s17-2"></a>

$$
2d-m=(P_M-P_N)^2+(A_M-A_N)(Q_M-Q_N)=O(\sqrt d). \tag{70}
$$

Write $C=MN-NM$. Multiplication gives $MN+NM=mI$ and $C^2=(m^2-4d^2)I$. If $m=2d$, then $M-N$ squares to zero and anticommutes with $M$. If nonzero, its one-dimensional rational kernel would be an invariant line of $M$. Thus the states coincide. For sufficiently large $d$ a close pair also cannot satisfy $m=-2d$.

Fix $m\ne\pm2d$. All rational matrix pairs with the given squares and trace product lie in one simultaneous rational conjugacy class, if any exist. Indeed, $I,M,N,MN$ are linearly independent. In a real diagonal basis for $M$ the diagonal entries of $N$ are $a,-a$ with $2\sqrt d\,a=m$, and the product of the off-diagonal entries is $d-a^2\ne0$. Thus the off-diagonal parts of $N,MN$ are independent, while $I,M$ span the diagonal matrices. The four matrices give a basis of the rational matrix algebra whose multiplication is determined by $M^2=N^2=dI,\ NM=mI-MN$. The correspondence between two such bases induces an algebra automorphism $\phi$. Choose a nonzero rational column $v$ with $\phi(E_{11})v=v$ and use the basis $v,\phi(E_{21})v$. The matrix-unit relations give $\phi(E_{ij})$ the matrix $E_{ij}$ in this basis. This proves rational conjugacy.

There is also an integral verification. For $M$ take the basis $e_1,Me_1$, of determinant $A\ne0$. The matrix of $M$ becomes $J=\left(\begin{smallmatrix}0&d\\1&0\end{smallmatrix}\right)$. To compare two pairs, clear a common denominator from both second matrices and write them as $(u,v;w,-u)$ and $(U,V;W,-U)$. Then

<a id="eq-s17-3"></a>

$$
u^2+vw=U^2+VW,\qquad v+dw=V+dW . \tag{71}
$$

A matrix commuting with $J$ has the form $(x,dz;z,x)$. The intertwining equations also require $(u-U)x+(v-dW)z=0$ and $(w-W)x-(u+U)z=0$. The two displayed identities make the determinant of these rows zero, so there is a nonzero integral solution. Moreover $x^2-dz^2\ne0$, since otherwise the nonsquare integer $d$ would be a rational square. Returning to integral coordinates and clearing denominators gives a nonsingular integral matrix simultaneously intertwining the two pairs. This is the implementation of rational conjugacy in the source.

Fix an integral pair. Other integral representatives have the form $(g^{-1}Mg,g^{-1}Ng)$. Scale $g$ by a rational scalar to make its entries coprime integers. The lattice $\Lambda=g\mathbb Z^2\subset\mathbb Z^2$ is stable under both matrices, and different bases of a given lattice change the pair only by simultaneous integral conjugation. Integral row and column reduction gives first invariant factor one, the greatest common divisor of the entries. The invariant factors are thus $(1,t)$ with $t=|\det g|$. The lattice is the inverse image of a free direct-summand line modulo $t$. Both $M,N$ preserve the line and act on it by scalars. Hence $C$ kills it. In a basis extending its generator, the first column of $C$ vanishes modulo $t$, giving $t\mid\det C=4d^2-m^2$.

For each prime $p$ the reduction $M\bmod p$ is nonscalar. For odd $p$, a scalar would imply $p\mid A,Q,P$, contrary to squarefreeness. At two, if $A,Q$ were even we would have $d\equiv P^2\pmod4$. Thus modulo $p$ we can take $v,Mv$ as a basis, since a matrix fixing each line is scalar, as seen from the coordinate axes and their sum. The basis lifts invertibly modulo $p^j$. In this basis $M$ becomes $\left(\begin{smallmatrix}0&d\\1&0\end{smallmatrix}\right)$. If it acts by $z$ on a free line with generator $(u,v')$, then $u=zv'$. Thus $v'$ is a unit and $z^2\equiv d\pmod{p^j}$. Each root determines at most one line. For odd $p\nmid d$ each unit root lifts uniquely at each level, so there are at most two roots. For odd $p\mid d$ there are none beyond the first level. There is one root modulo two and none modulo four. The Chinese remainder theorem and the divisibility restriction on $t$ bound the number of integral conjugacy classes by

<a id="eq-s17-4"></a>

$$
\sum_{t\mid |4d^2-m^2|}2^{\omega(t)}
 \le \tau(|4d^2-m^2|)^2\ll_\epsilon d^\epsilon \tag{72}
$$

where $|m|=O(d)$. The elementary divisor bound follows since $j+1\le p^{\eta j}$ for all sufficiently large $p$, and each smaller prime contributes a finite constant factor.

We must also count the reduced pairs in one integral conjugacy class. Fix a reduced pair in that class. An integral conjugating matrix $g$ between two reduced pairs satisfies two linear matrix equations. Their rational solution space has dimension one because a matrix commuting with $M,N$ commutes with the full matrix algebra. The coefficients are $O(\sqrt d)$ by $P^2<d,(A+Q)^2<4d$. Third-order minors of three independent rows give a nonzero integral solution, so the primitive solution $g$ has entries of absolute value $O(d^{3/2})$.

Use $i$ as base point in the upper half-plane. The axis of $M$ joins the slopes of its eigenlines. The distance from $i$ to every reduced axis is at most $\operatorname{arsinh}(1)$. Indeed, send the endpoints $\alpha,\beta$ to $0,\infty$ by a real fractional linear map. The hyperbolic sine of the distance to the vertical axis is the absolute horizontal coordinate divided by height, giving $|A-Q|/(2\sqrt d)<1$. For negative determinant include complex conjugation to preserve the upper half-plane isometrically. If the target matrix is $g^{-1}Mg$, then $gi$ lies within fixed distance of the initial axis. By $2\cosh\operatorname{dist}(i,gi)=\sum g_{ij}^2$ it suffices to count orbit points whose distance from $i$ is $O(\log d)$. Distinct points in the modular orbit of $i$ are uniformly separated and its stabilizer has bounded order, both by integrality in the same distance formula. Project the points to the axis. The projections lie in an interval of length $O(1+\log d)$ by the triangle inequality. Cover it by unit segments. Disks of fixed radius contain boundedly many separated points, so a single integral conjugacy class contributes $O(1+\log d)$ reduced pairs.

Hence the total number of off-diagonal ordered pairs in the same box is $O_\epsilon(d^{1/2+\epsilon})$, since there are $O(\sqrt d)$ possible traces. If $n_j$ are the box occupancies, Cauchy's inequality gives

<a id="eq-s17-5"></a>

$$
R(d)^2\le B\sum_j n_j^2\ll_\epsilon d^{s/2}(R(d)+d^{1/2+\epsilon}). \tag{73}
$$

Considering the two terms on the right separately, there is an absolute $\delta>0$ such that a packet missing the word satisfies $R(d)\ll d^{1/2-\delta}$. For example, take $\epsilon=(1-s)/4,\ \delta=(1-s)/8$.

### 17.3 A lower count from roots at arbitrarily large moduli

Write $\rho(a)=\#\{b\bmod a:b^2\equiv d\pmod a\}$ and $S(X)=\sum_{a\le X}\rho(a)$. For each fixed $d$ we prove

<a id="eq-root-limsup"></a>

$$
\limsup_{X\to\infty}S(X)/X\ \ll\ R(d)\,\log(2d)/\sqrt d, \tag{74}
$$

with an absolute implied constant. The limit is taken at fixed $d$.

Associate to each $(a,b\bmod a)$ the form $aX_1^2-2bX_1Y_1+((b^2-d)/a)Y_1^2$ together with its marked first column $(1,0)$. By the basis changes in Section 16.1, allowing an overall sign, we reach a reduced form $F$ with a marked vector $(u,v)$ satisfying $|F(u,v)|=a$. Further complete-quotient steps change the vector by the inverse basis transformation. Put

<a id="eq-s17-7"></a>

$$
T_F(u,v)=\log\left|\frac{u-\alpha v}{u-\beta v}\right|. \tag{75}
$$

Both roots are irrational and the marked vector is nonzero. If $(u,v)=(h u'+v',u')$, then

<a id="eq-s17-8"></a>

$$
T_F(u,v)=T_{F'}(u',v')+\lambda_F,qquad
 \lambda_F=\log((h-\alpha)/|h-\beta|)>0 . \tag{76}
$$

Since $(\beta-h)^{-1}=\beta'\le2\sqrt d$ we also have $\lambda_F\le\log(6d)$. Accumulating these positive step lengths around the cycle in both directions gives unbounded sums of either sign. We can therefore choose a state with $0\le T_F(u,v)\le\lambda_F$. Conversely, given $F,u,v$ we recover $a$, and the middle coefficient gives at most a constant number of values of $b\bmod a$. For a fixed determinant sign, complements of the primitive column $(u,v)$ differ by integral multiples of it. Thus the half-middle coefficient changes by a multiple of $F(u,v)$. Only the determinant and overall signs remain.

For one reduced state count the lattice points satisfying $0<|F(u,v)|\le X$ and $0\le T_F(u,v)\le\log(6d)$. Put $U=u-\alpha v,V=u-\beta v$, so $F=AUV$ and the absolute Jacobian of the linear change is $2\sqrt d/A$. In each quadrant the absolute Jacobian from $(|UV|,\log|U/V|)$ to $(U,V)$ is $1/2$. Consequently the area in the original plane is $X\log(6d)/\sqrt d$. For fixed $d,F$ the region is the dilation of the bounded Jordan-measurable region for $X=1$ by $\sqrt X$. The ratio bounds imply boundedness, and the boundary consists of radial segments and hyperbolic arcs. Scaling the grid to mesh $1/\sqrt X$ gives Riemann sums. The count divided by $X$ tends to the unit-scale area. There are finitely many states for each $d$, proving [(74)](#eq-root-limsup).

Put $q=4d$, and on integers not coprime to $q$ set $\chi_d=0$. Write $d=2^e m$ with $m$ odd and $e=0,1$. On positive integers $n$ coprime to the modulus define

<a id="eq-s17-9"></a>

$$
\chi_d(n)=(-1)^{e(n^2-1)/8+((m-1)/2)((n-1)/2)}
                  \prod_{p\mid m}(n/p), \tag{77}
$$

Here $(n/p)$ takes the value one on nonzero squares and $-1$ on the other units. The squares form a subgroup of index two, so these factors are multiplicative characters. The sign factors are also multiplicative, as one checks modulo eight. The resulting function has period $q$. At an odd prime $l\nmid d$ its value equals $(d/l)$. To see the reciprocity calculation, the absolute values of the least absolute residues of $a,2a,\ldots,((l-1)/2)a$ modulo $l$ permute $1,\ldots,(l-1)/2$. Multiplication gives $(a/l)=(-1)^N$, where $N$ counts negative signs. Euler's criterion follows from Fermat's little theorem because $X^{(l-1)/2}-1$ already has all nonzero squares as roots. For $a=2$, counting $j>l/4$ gives $(2/l)=(-1)^{(l^2-1)/8}$. For positive odd $a$, sum $aj=l\lfloor aj/l\rfloor+(aj\bmod l)$ modulo two and replace residues greater than half the modulus by their least absolute values. This gives $N\equiv\sum_{1\le j\le(l-1)/2}\lfloor aj/l\rfloor\pmod2$. Take $a=p$ to be a different odd prime and interchange $p,l$. The two floor sums count the lattice points on opposite sides of the diagonal in a rectangle containing $(p-1)(l-1)/4$ points. Multiplication over prime factors gives the formula.

These characters are nonprincipal, and the product of two belonging to distinct $d$ is nonprincipal. At every odd prime factor the local factor is a nonprincipal quadratic character whose sign can be changed independently by CRT. If their odd prime supports agree, squarefreeness forces the two distinct $d$ to differ by a factor of two. Their quotient on units modulo eight is $(2/n)$, also nonprincipal. If the odd support is empty only $d=2$ requires checking. In particular every nonprincipal character sums to zero on a period, by multiplication by a unit of value $-1$.

Comparing Euler factors in the half-plane of absolute convergence $\Re z>1$ gives

<a id="eq-s17-10"></a>

$$
\sum_{a\ge1}\rho(a)a^{-z}=\frac{\zeta(z)L(z,\chi_d)}{\zeta(2z)},\qquad
 L(z,\chi)=\sum_{n\ge1}\chi(n)n^{-z}. \tag{78}
$$

Each positive power of a split prime has two roots, each positive power of an inert prime has none, and a ramified prime has one root only at the first power. These give the three local factors, with CRT for general moduli. For real $z\downarrow1$ partial summation expresses the left side as $z\int_1^\infty S(t)t^{-1-z}\,dt$. After multiplication by $z-1$ the contribution of any fixed bounded initial interval tends to zero. By [(74)](#eq-root-limsup) and the residue one of $\zeta$ at one, we obtain

<a id="eq-state-lower"></a>

$$
R(d)\gg \frac{\sqrt d}{\log(2d)}L(1,\chi_d). \tag{79}
$$

### 17.4 A pointwise lower bound for character values at one

To compare [(79)](#eq-state-lower) with the power saving in Section 17.2, we prove that for every $\eta>0$ there is a constant $c_\eta>0$ such that every $d$ in this family satisfies $L(1,\chi_d)\ge c_\eta(4d)^{-\eta}$.

For a nonprincipal character $\chi$ of period $q$ the absolute partial sums are bounded by $q$. Consequently

<a id="eq-s17-12"></a>

$$
L(z,\chi)=z\int_1^\infty\Big(\sum_{n\le t}\chi(n)\Big)t^{-z-1}\,dt \tag{80}
$$

is holomorphic on $\Re z>0$ and bounded on $\Re z\ge1/2$ by $O(q(1+|z|))$. Splitting the series at $q$ likewise gives $|L(1,\chi)|\le \log q+O(1)$. Substituting $\lfloor t\rfloor=t-\{t\}$ for the partial sum gives $\zeta(z)=z/(z-1)-z\int_1^\infty\{t\}t^{-z-1}\,dt$. In particular zeta is negative on $(0,1)$.

Every real nonprincipal character satisfies $L(1,\chi)>0$. Its Euler product is positive to the right of one on the real axis. If it vanished at one, then $G(z)=\zeta(z)L(z,\chi)$ would be holomorphic throughout $\Re z>0$. Its Dirichlet coefficients $a_n$ are nonnegative and satisfy $a_{j^2}\ge1$ by the Euler factors. Taylor-expand about two and evaluate at $2-3/2$, within the disk of convergence. All terms $(3/2)^k\sum_n a_n n^{-2}(\log n)^k/k!$ are nonnegative. Interchanging summations gives $\sum_n a_n n^{-1/2}<\infty$, contradicted by the harmonic subseries at squares.

Take $0<\theta<\min(1/4,\eta/32)$. If some character $\chi_0$ of the family has a real zero in $(1-\theta,1)$, fix this character and one such zero $\beta$. For each remaining $\chi=\chi_d$ take

<a id="eq-s17-13"></a>

$$
F(z)=\zeta(z)L(z,\chi_0)L(z,\chi)L(z,\chi_0\chi). \tag{81}
$$

The product character is nonprincipal with period dividing $q_0q$. Here $F(\beta)=0$. If there is no such character, fix $\beta=1-\theta/2$ and for all $\chi$ take $F(z)=\zeta(z)L(z,\chi)$. Positivity at one and the absence of real zeros give $F(\beta)<0$. In either case the only possible pole of $F$ on $\Re z>0$ is simple at one. Denote its residue by $H$. The coefficients satisfy $a_n\ge0,a_1=1$. In the four-factor case the unramified local factors are $(1-t)^{-4}$ or $(1-t^2)^{-2}$. At a ramified prime, deleting factors with character value zero leaves $(1-t)^{-1}$, $(1-t)^{-2}$ or $(1-t^2)^{-1}$, where $t=p^{-z}$.

Take $k=8$. For real $X>2$ we have

<a id="eq-s17-14"></a>

$$
\sum_{n<X}a_n n^{-\beta}(1-n/X)^k
 = F(\beta)+H X^{1-\beta}\frac{k!}{\prod_{j=0}^k(1-\beta+j)}
       +O_{\chi_0,\beta}(q^2 X^{1/2-\beta}). \tag{82}
$$

To see this, integrate on $\Re w=2$ the function
$F(\beta+w)X^w k!/\prod_{j=0}^k(w+j)$ and divide by $2\pi i$. Termwise integration is justified by absolute convergence. For a single term $(X/n)^w$ with $X/n>1$, closing to the left gives the binomial expansion from the residues at $0,-1,\ldots,-k$. For $X/n<1$, closing to the right gives zero. At $X=n$ the same value follows by continuity. Move the original line to $\Re w=1/2-\beta$, crossing only $0,1-\beta$. The integral representations above bound $|F|\ll_{\chi_0} q^2(1+|\Im w|)^4$ on the new line and at large imaginary part throughout the intervening strip. The denominator has degree nine, so the horizontal integrals vanish and the stated error follows. The same bound in the two-factor case needs no $\chi_0$.

Take $X=q^{16}$. The error tends to zero since $\beta>3/4$. The left side is at least $(1-1/X)^8$, while $F(\beta)\le0$. Hence $H\gg_{\chi_0,\beta}q^{-16(1-\beta)}$. In the four-factor case $H=L(1,\chi)L(1,\chi_0)L(1,\chi_0\chi)$ and the last two factors have product $O_{\chi_0}(\log(2q))$. In the two-factor case $H=L(1,\chi)$. This gives the required $q^{-\eta}$ lower bound. Positivity for the fixed $\chi_0$ and the finitely many initial characters absorbs these into the constant.

### 17.5 Occurrence of adjacent ones

**Theorem 21.** Every sufficiently large squarefree $d\equiv2,3\pmod4$ admits a reduced state whose continued-fraction period contains adjacent ones. Consequently there exists an integer $N$ such that every $n\ge N$ admits integers $x,y,z$ with $n=x^2+y^2-z^2$ and all three squares at most $n$.

Apply the bound of Section 17.4 with $\eta=\delta/2$ in [(79)](#eq-state-lower). The ratio of the lower bound to the upper bound for missing the word in Section 17.2 is at least a constant times $d^{\delta/2}/\log(2d)$, which tends to infinity. Thus every sufficiently large discriminant in this family has a hit, and Section 16 gives a bounded representation. Section 1 handles the other residue classes modulo four of squarefree integers. The fixed square-class theorem and squarefree reduction in Sections 8 and 9 give representations for every sufficiently large integer.

With $s=255/256$, Section 17.2 gives $R(d)\ll d^{1/2-1/2048}$ when the word is absent. Absorbing the implied constant using $1/2048>1/4096$, we find that all sufficiently large discriminants missing the word satisfy $R(d)^{4096}\le d^{2047}$, while the strict reverse inequality holds for every sufficiently large remaining discriminant. Both thresholds are independent of $d$.

**Formal verification.** Lean defines $R(d)$ as the length of a finite list without duplicates. Its membership theorem and, for $A>0$, the uniqueness of $Q=(d-P^2)/A$ show that it counts exactly the reduced states. For $1\le A\le k=\lfloor\sqrt d\rfloor$ every congruence root $b$ also has a unique center $P=k-((k-b)\bmod A)$. The admissible centers are precisely the roots in $k-A<P\le k$. As an offline cross-check, the counts of roots and actual reduced states agreed at every small denominator for the 612 relevant squarefree parameters with $d\le1500$. All 271,948 distinct unordered reduced pairs satisfied the trace and commutator identities.

The source verifies the same-box trace bound, the diagonal case of trace $2d$, the determinant of the commutator, the index divisibility from a common stable line, the root criterion for invariant lines of the companion matrix, the integral certificate for simultaneous rational conjugacy, the cylinder-length loss from excluding two digits and the finite-box Cauchy inequality. The theorem `statement_of_size_bounds` derives the assertion from **ReducedSizeLower** and **MissedSizeUpper**. Section 18 presents the discrete argument used in Lean.

## 18. Discrete counting and Lean verification

### 18.1 Counting congruence roots at square scales

Let $k^2<d<(k+1)^2$ with integers $k,T\ge1$. Let $S(X)$ count congruence roots as in Section 17.3 and let $R(d)$ be the number of reduced states. The Lean theorem `root_count_comparison` gives

<a id="eq-s18-1"></a>

$$
S(dT^2)\le 128\, R(d)\,(\lfloor\log_2 k\rfloor+3)\,kT^2, \tag{83}
$$

with a constant valid simultaneously for $d,T$. This finite estimate supplies the reduced-state lower bound in place of the area argument.

Choose $1\le n\le dT^2$ and a root modulo it. Reduce its binary form while carrying an integral basis with first column $(u,v)$. Translation puts the middle parameter in $k-A<P\le k$. If $A>k$, put $Q=(d-P^2)/A$. Then $0<|Q|<A$, and exchanging the axes and adjusting signs strictly decreases the leading coefficient. When $A\le k$ the state is reduced. For the reduced form $F(u,v)=Au^2-2Puv-Qv^2$, use interchange and sign changes to obtain $u,v\ge0$. Put $h=\lfloor(k+P)/A\rfloor$. If $v>0$ and $u>hv$, the complete-quotient step replaces the vector by $(v,u-hv)$, decreasing its coordinate sum. Eventually $v=0$ or $0\le u\le hv$. All steps preserve $|F(u,v)|=n$. For fixed form, vector and sign the root is unique. Two complements completing the first column to a basis of the same orientation differ by an integral multiple of it, so the half-middle coefficient is unique modulo $n$. Changing signs allows at most one further root.

On the axis there is only $(1,0)$. In every other row $-F(u,v)\ge v^2$. Indeed, the concave quadratic in $u$ given by $-F$ is at least $v^2$ at both endpoints $0,hv$. When $v^2\le4AT^2$, encode by the integer $hv^2+u$. The bounds $0\le u\le hv$ allow unique decoding, and $Ah\le2k$. When $v^2>4AT^2$, group by $V=T2^j\le v<2V$ and record the sign of $Au-Pv$. The identity

<a id="eq-s18-2"></a>

$$
(Au-Pv)^2=dv^2-An \tag{84}
$$

gives $2|Au-Pv|\ge kv$. For fixed $v$ and sign, distinct values of $u$ give values of $n$ spaced by at least $kv$. Thus the integer $v-V+V\lfloor n/(kV)\rfloor$ also decodes uniquely. Both codes lie in $[0,32kT^2)$, and $v^2\le dT^2$ gives $j\le\lfloor\log_2 k\rfloor$. Combining the two signs, separate codes for the axis and small rows, and the choice of reduced state gives the bound.

Lean calls the remaining arithmetic lower bound `RootDensityLower`. For each integer $m\ge1$ it requires a common threshold such that every squarefree $d\equiv2,3\pmod4$ above it has some integer $T\ge1$ satisfying

<a id="eq-s18-3"></a>

$$
(dT^2)^m\le d\,S(dT^2)^m . \tag{85}
$$

From this input `reduced_lower_of_root_density` proves `ReducedSizeLower`, including the absorption of the logarithm and the choice of threshold.

### 18.2 Exact coefficients at prime powers

Let $\rho_d(n)$ count square roots of the discriminant parameter modulo $n$. For our fundamental discriminants, if $p=2$ or $p\mid d$, put $c_p=0$. At other primes, according as $d$ is or is not a square in the units modulo $p$, take $c_p=1,-1$. Lean verifies for every prime and $j\ge0$ that

<a id="eq-s18-4"></a>

$$
\rho_d(p^{j+1})=c_p^j(1+c_p),\qquad
 \rho_d(uv)=\rho_d(u)\rho_d(v)\quad ((u,v)=1,\ u,v>0). \tag{86}
$$

At an odd split prime, roots lift at every level. If $x,y$ are roots, then $p^{j+1}\mid(x-y)(x+y)$. The two factors cannot both be divisible by $p$, so $x\equiv y$ or $-y\pmod{p^{j+1}}$. The two roots are distinct. For odd $p\mid d$ the only root modulo $p$ is zero, and a root modulo $p^2$ would imply $p^2\mid d$. At two there is one root modulo two and none modulo four. For coprime moduli Bézout's identity constructs a bijection between the root lists. The theorems `prime_power_root_coefficient`, `localRoots_multiplicative` and `rootTable_length_sum` verify the local formulas, multiplicativity and $S(X)=\sum_{n\le X}\rho_d(n)$, respectively.

### 18.3 Reduced representatives in an integral conjugacy class

Let $F,G$ be two reduced forms for the same $d$ with mixed trace $m$ and $m^2\ne4d^2$. Write them as $AX^2+BXY+CY^2$ and $aX^2+bXY+cY^2$ and put

<a id="eq-s18-5"></a>

$$
r=Ab-aB,\quad s=Ac-aC,\quad t=Bc-bC. \tag{87}
$$

The resultant $s^2-rt=m^2-4d^2$ is a nonzero integer. Eliminating the leading term gives

<a id="eq-s18-6"></a>

$$
(s^2-rt)y^3=(arx+(br-as)y)F(x,y)-(Arx+(Br-As)y)G(x,y). \tag{88}
$$

Interchanging $x,y$ gives the other coordinate bound. If all coefficients and the two form values at the vector have absolute value at most $K$, then $H=\max(|x|,|y|)$ satisfies $H^3\le12 K^4H$. The source uses the looser integer bound $H\le12K^4$.

For each column of an integral basis change one may take $K=3k$ since both initial and final forms are reduced. Consider two candidate columns $(x,y),(X,Y)$ with positive denominators in the same dyadic interval and with $Ax-Py,AX-PY$ of the same sign. The identity

<a id="eq-s18-7"></a>

$$
((Ax-Py)Y)^2-d(yY)^2=A Y^2F(x,y) \tag{89}
$$

and $|F|\le3k$ place the nonnegative quantities $|Ax-Py|Y$ and $|AX-PY|y$ at distance from $\lfloor\sqrt{d(yY)^2}\rfloor$ at most $8A$. Subtracting gives $|xY-Xy|\le16$. Fix one column. The determinant with a second column takes at most 33 values. Columns with equal determinant differ by an integral multiple of the fixed primitive column. Their denominator difference is strictly smaller than its denominator, so they coincide. Including signs and the horizontal column yields at most $134(1+\lfloor\log_2 H_0\rfloor)$ choices, where $H_0=12(3k)^4$. Taking two columns gives

<a id="eq-s18-8"></a>

$$
\#\{\text{reduced ordered pairs in one integral conjugacy class}\}
 \le [134(1+\lfloor\log_2 H_0\rfloor)]^2. \tag{90}
$$

This proves `reduced_orbit_multiplicity` using only integers. The squared logarithm is $o(d^\epsilon)$ for every $\epsilon>0$.

For the continued-fraction covering, `surviving_mass_bound` checks a two-digit recurrence on the finite alphabet $1,\ldots,M$. With initial denominators $q>0,\ 0\le r\le q$, the first digit $i$ gives denominators $iq+r,q$ and interval length $1/((iq+r)(iq+r+q))$. The sum over $i$ telescopes, and the subcylinder of two ones occupies at least $1/8$ of the parent. In $m$ disjoint pairs of positions exclude the word $11$. The remaining total length is at most $(7/8)^m/(q(q+r))$, uniformly for all finite $M\ge1$.

### 18.4 All integral conjugacy classes at fixed mixed trace

For $D=|4d^2-m^2|>0$ put $J_d(D)=\sum_{t\mid D}\rho_d(t)$, with $t$ running over positive divisors. The Lean theorem `fixed_trace_count` bounds the number of all reduced ordered pairs of mixed trace exactly $m$ by

<a id="eq-s18-9"></a>

$$
2J_d(D)\,[134(1+\lfloor\log_2(12(3k)^4)\rfloor)]^2 . \tag{91}
$$

More precisely, it applies to any list of such pairs without repetitions.

Fix a reduced pair $(M,N)$. By simultaneous rational conjugacy, for another pair $(M',N')$ of the same mixed trace choose a nonsingular integral matrix $H$ with $MH=HM', NH=HN'$. After dividing out the common factor of the four entries there are four integer weights such that the weighted sum of the entries of $H$ is one. Write $t=\det H$, retaining its sign. Each column of $B=MH$ is an integer combination of the columns of $H$, and each row is an integer combination of the rows of $H$. Thus

<a id="eq-s18-10"></a>

$$
H_{ij} B_{kl}-B_{ij}H_{kl}\equiv0\pmod t. \tag{92}
$$

First replace the first term by $H_{kj}B_{il}$. The difference is an integral combination of column determinants. A second replacement gives the second term, with difference an integral combination of row determinants. Sum over $i,j$ with the indicated weights. This gives an integer $z$ such that $MH\equiv zH\pmod t$, and likewise $NH\equiv wH\pmod t$. From $M^2=dI$ we get $(d-z^2)H\equiv0$. Multiplying $(MN-NM)H\equiv0$ on the left by the adjugate of the commutator gives $\det(MN-NM)H\equiv0$. Taking weighted sums again gives $t\mid D$ and $z^2\equiv d\pmod{|t|}$. Use as label the signed integer $t$ and the canonical representative $0\le z<|t|$.

Each label gives at most one simultaneous integral conjugacy class. Write $M=(P,Q;A,-P)$. The entries of $M-zI$ are coprime. A common even divisor would make $A,Q$ even, contrary to the impossibility of $d\equiv P^2\pmod4$. For an odd common divisor $s>1$ we get from $s\mid2P$ that $s\mid P$, forcing $s^2\mid d$. Suppose $H,K$ have the same label. Form $V$ from one column of each. Then $(M-zI)V\equiv0\pmod t$. Multiply on the right by $\operatorname{adj}(V)$. Coprimality of the entries of $M-zI$ gives $t\mid\det V$. Thus each entry of $\operatorname{adj}(H)K$ is divisible by $t$ and $H^{-1}K$ is integral. It has determinant one and simultaneously intertwines the two target pairs. Apply Section 18.3 to each label. There are $2J_d(D)$ labels, as claimed.

Furthermore $J_d(D)$ satisfies a uniform subpower bound for all relevant $d$. For coprime $u,v$ every divisor of $uv$ has the form $ab$ with $a\mid u,b\mid v$. Summing $\rho_d(ab)=\rho_d(a)\rho_d(b)$ gives $J_d(uv)\le J_d(u)J_d(v)$. At prime powers $J_d(p^a)\le 2(a+1)$. Fix $e\ge1$ and choose $C\ge1$ such that for every $a\ge1$ we have $[2(a+1)]^e\le C2^a$. For $p>4^e$ the inequality $2(a+1)\le4^a$ bounds the left side directly by $p^a$. Remove one whole prime power at a time. Each $p\le4^e$ contributes the factor $C$ at most once, giving $J_d(D)^e\le B_eD$ with constant independent of $d,D$. Combining this with the exact count and absorbing logarithms, Lean's `fixed_trace_subpower` gives the following. For each $e\ge1$ there is one threshold beyond which, for all $|m|\le3d,\ m^2\ne4d^2$, the $e$th power of the fixed-trace reduced-pair count is at most $d$.

Suppose the boxes together contain distinct reduced states and have diameter at most $H$ in each coefficient, with $H^2\le d$. Same-box traces lie in $[2d-2H^2,2d+H^2]$. Only diagonal pairs have trace $2d$, and the previous theorem covers the other traces. Suppose the boxes contain all $R(d)$ states, with $B$ boxes. For each fixed $e\ge1$ and every sufficiently large $d$ the theorem `coefficient_box_second_moment` gives an integer $W$ with $W^e\le d$ such that

<a id="eq-s18-11"></a>

$$
R(d)^2\le B\big(R(d)+(3H^2+1)W\big). \tag{93}
$$

This counts the ordered pairs directly, with Cauchy's inequality for the lower bound. The source also checks the exponent comparison. Suppose a packet missing the word has a cover with $1\le H,\ H^4\le Cd,\ B^{2h}\le d^{h-1}$ for absolute constants $h\ge2,C$. Taking $q=8h$ gives, for sufficiently large such $d$, the inequality $R(d)^{2q}\le d^{q-1}$. This is `missed_upper_of_coefficient_cover`.

### 18.5 Rational endpoints and a grid cover uniform in the digits

Lean uses a finite cover. For a reduced state $F=(A,P,Q)$ put $x=A/(k+P),\ y=Q/(k+P)$. Both belong to $[0,1]$, and $y$ is the first projection with $A,Q$ interchanged. The reduction inequality is symmetric in $A,Q$. Write the next state as $(A',P',Q')$ with digit $a$. The identities $AA'=d-P'^2,\ aA=P+P'$ give

<a id="eq-s18-12"></a>

$$
\left(x-\frac{1}{a+A'/(k+P')}\right)(k+P)\big(a(k+P')+A'\big)=d-k^2. \tag{94}
$$

The right side lies between zero and $2k$, and the product of the two denominator factors on the left is at least $k^2$. Thus the one-step error is at most $2/k$. On $[0,1]$ the map $u\mapsto1/(a+u)$ is 1-Lipschitz. For each $m$ the first projection of every reduced state missing the word is therefore within $4m/k$ of an allowed cylinder of length $2m$. Applying the same result to the interchanged form treats the second projection. It suffices to group successive digits into disjoint pairs and exclude $(1,1)$ in each pair.

The reverse estimate is also uniform. From $AQ=d-P^2$ we have

<a id="eq-s18-13"></a>

$$
0\le P+(k+P)xy-k=(d-k^2)/(k+P)\le2. \tag{95}
$$

Let $u,v,P'$ be the corresponding data for a second state. If $k|x-u|,k|y-v|\le E$, then $k|xy-uv|\le2E$. Subtract the two remainder identities and use $1+uv\ge1$ and $P\le k$ to obtain $|P-P'|\le4E+2$. Since $A=(k+P)x,\ Q=(k+P)y$, all three coefficient differences are at most $6E+2$. The two estimates are `missed_cylinder_approximation` and `coefficients_close_of_projections`.

Take arbitrary integers $K,M\ge1$ and grid scale $N=K^4$. Label a one-dimensional cell by $\lfloor Nv\rfloor$. The theorem `surviving_grid_cover` supplies one list containing the labels for all allowed words of length $2m$ on $1,\ldots,M$ and all tails $v\in[0,1]$. Its length is at most

<a id="eq-grid-cover"></a>

$$
14K^4(7/8)^m+9\,7^{2m}K^3. \tag{96}
$$

Write the prefix map as $(p+u v)/(q+r v)$ with $q\ge1,0\le r\le q,|pr-uq|=1$. If the terminal denominator satisfies $q\le K^2$, all its values are within $1/q^2$ of $p/q$, using at most $2N/q^2+5$ grid labels. Since $q^2\le N$ and the cylinder length is $1/(q(q+r))$, this count is at most $14N$ times the cylinder length. Summing over allowed terminal states and using the contraction from Section 18.3 gives the first term.

For the remaining words, stop when the denominator first exceeds $K^2$. If the preceding denominator is $q\le K^2$, then the next digit $a$ satisfies $aq+r>K^2$ and hence $1/(a+v)\le2q/K^2$. All crossing subcylinders of this prefix lie within $2/(K^2 q)$ of $p/q$. Together they use at most $4K^2/q+5$ grid labels. Give each digit $i$ weight $w_i=8^{\lfloor\log_4 i\rfloor}$. Then $w_i^2\le i^3$ and $\sum_{i=1}^M1/w_i\le6$, since a full block $[4^j,4^{j+1})$ contributes $3/2^j$. The prefix weight product $W$ satisfies $W^2\le q^3$, so when $q\le K^2$ we have $W\le Kq$. Multiplying the label count by $W$ gives at most $9K^3$. Induct on the remaining length $L$ and sum over children with weights $1/w_i$. The number of possible crossing-prefix labels times $W$ is at most $9\cdot7^L K^3$. The empty prefix has weight one, so putting $L=2m$ proves [(96)](#eq-grid-cover), uniformly in the alphabet cutoff and the last partial quotient.

Set $j=\lfloor\log_2 k/512\rfloor,\ n_0=2^j,\ K=n_0^{64},\ N=n_0^{256},\ m=8j$. Then $N^2\le k<2^{512}N^2$. By $2(7/8)^8\le1$ and $7^{16j}\le n_0^{48}$ the right side of [(96)](#eq-grid-cover) is at most $23n_0^{255}$. Group states by one grid label for each projection. The difference in either projection for two members of a group, multiplied by $k$, is at most $8m+k/N\le(2^{512}+64)N$. We may therefore take $H=6(2^{512}+64)N+2$ with $H^4\le C d$, where $C=(6(2^{512}+64)+2)^4$. The number of boxes satisfies $B\le529n_0^{510}$. When $n_0\ge529$, we have $B^{1024}\le(n_0^{1024})^{511}\le d^{511}$.

The theorem `missed_coefficient_cover` checks this construction, giving `missed_size_upper` unconditionally. The exponent comparison of Section 18.4 takes $h=512, q=4096$ and yields, for sufficiently large discriminants missing the word, $R(d)^{8192}\le d^{4095}$. The paper argument in Section 17.5 uses different constants. Both power savings suffice for Theorem 21.

### 18.6 Reduction to a congruence-root density

Keeping the explicit exponents, the only hypothesis of `statement_of_single_density` is `RootDensityAt 16384`. In real inequalities it asks for one threshold such that every squarefree $d\equiv2,3\pmod4$ above it has an integer $T\ge1$ with

<a id="eq-s18-15"></a>

$$
\frac{S_d(dT^2)}{dT^2}\ \ge\ d^{-1/16384}. \tag{97}
$$

The definition uses the equivalent integer-power inequality. One may also start at an arbitrary scale. If $X\ge d>0$, take $T=1+\lfloor\sqrt{\lfloor X/d\rfloor}\rfloor$. Then $X\le dT^2\le4X$. Thus it suffices for each large $d$ to find some $X\ge d$ satisfying $X^{32768}\le d S_d(X)^{32768}$. Monotonicity of the root table and $4^{32768}\le d$ imply the preceding fixed-exponent inequality. These steps are `round_root_density_scale` and `statement_of_arbitrary_scale_density`. The sufficient exponents at square and arbitrary scales are 16384 and 32768, respectively.

The scale $X$ may depend on $d$. The threshold for $d$ must be common to the family.

## 19. Periodic characters, square factors and the fixed-discriminant mean

To prove the density condition in Section 18.6, define
$\chi_d(n)=0$ when $n$ is even, and otherwise take the Jacobi symbol $(d/n)$.
Quadratic reciprocity gives period $4d$. At an odd prime use the quadratic-residue characterization of the Legendre symbol,
and at two use the definition. Thus $\chi_d(p)$ equals the local sign of Section 18.2.
For $d\equiv3\pmod4$ take $n=2d-1$, so $n\equiv1\pmod4$ and
$(d/n)=(n/d)=(-1/d)=-1$. For $d=2m\equiv2\pmod4$ take
$n=4m+1\equiv5\pmod8$, giving $(2/n)=-1,(m/n)=(n/m)=1$.
This negative value occurs on a unit modulo $4d$. Multiplication by it permutes a complete period, forcing the period sum to vanish.
Hence partial sums from one to any upper endpoint have absolute value at most $4d$.

Put $D_2 f(k^2)=f(k)$ and on positive nonsquares set $D_2 f=0$.
Let $*$ denote Dirichlet convolution and let $\mathbf1$ be the constant one function on positive integers.
For every positive modulus Lean verifies

<a id="eq-s19-1"></a>

$$
\rho_d=\mu^2*\chi_d=(D_2\mu)*\mathbf1*\chi_d,\qquad
 (D_2\mathbf1)*\rho_d=\mathbf1*\chi_d . \tag{98}
$$

Here $\mu^2$ denotes the pointwise square. At $p^{j+1}$ the right side of the first identity,
$\mu^2*\chi_d$, has two potentially nonzero summands. Their sum is
$\chi_d(p)^j(1+\chi_d(p))$, exactly the verified root count. Coprime multiplicativity extends the equality to every positive modulus.
If $n=v^2u$ with $u$ squarefree, the prime exponents give
$k^2\mid n\iff k\mid v$. Hence the square-supported Möbius weights sum to
$\sum_{k\mid v}\mu(k)=[v=1]$. Uniqueness of the squarefree part likewise gives
$(D_2\mathbf1)*\mu^2=\mathbf1$.

Put $A_d(X)=\sum_{k=1}^{\lfloor\sqrt X\rfloor}S_d(\lfloor X/k^2\rfloor)$.
Rearranging the convolution over the hyperbola $ab\le X$ gives
$A_d(X)=\sum_{b\le X}\chi_d(b)\lfloor X/b\rfloor$.
Write $H_d(V)=\sum_{b\le V}\chi_d(b)/b$. For $1\le V\le X$ we have

<a id="eq-s19-2"></a>

$$
\left|A_d(X)/X-H_d(V)\right|\le V/X+8d/(V+1). \tag{99}
$$

Each of the first $V$ terms has rounding error at most one. In the tail, first fix $a$.
The inner character sum ranges over $V<b\le X/a$ and has absolute value at most $8d$.
Only $a\le X/(V+1)$ contribute. By bounded partial sums and Dirichlet's test,
the sums $H_d(V)$ in natural order converge to a limit denoted by $L_d$.
Taking $V=\lfloor\sqrt X\rfloor$ gives $A_d(X)/X\to L_d$.

Finite inequalities suffice to pass from this limit to the unweighted root count. If for every $Y\ge d$ we have
$B S_d(Y)\le Y$, then

<a id="eq-s19-3"></a>

$$
B A_d(X)\le 2X+\lfloor\sqrt X\rfloor B S_d(d). \tag{100}
$$

Indeed, for $k\ge2$ we have
$\lfloor X/k^2\rfloor\le\lfloor X/(k-1)\rfloor-\lfloor X/k\rfloor$,
and summing gives the main term. Each scale below $d$ contributes at most $B S_d(d)$.
For fixed $d$ the second term is $o(X)$. If $X\le bA_d(X)$ for arbitrarily large $X$,
taking $B=4b$ produces some $Y\ge d$ satisfying $Y\le 4b S_d(Y)$.
Suppose there is a uniform $c>0$ such that $L_d d^{1/65536}\ge c$. Take
$b=\lceil 2d^{1/65536}/c\rceil$. Then $bL_d\ge2$ and
$b^{65536}\le C d$ with $C=\lceil 2/c+1\rceil^{65536}$.
When $4^{65536}C\le d$ we have $(4b)^{32768}\le d$, giving the arbitrary-scale inequality of Section 18.6.
Lean verifies the limits, integer rounding and common threshold in this deduction.

In the exceptional-character branch of Section 17.4, after fixing $e>0$ we need only consider $d>2e$.
The squarefree integer $d$ has an odd prime factor $p\nmid 2e$, since otherwise $d\mid2e$.
Write $de=2^jpm$ with $m$ odd and $p\nmid m$. By CRT choose
$n\equiv1\pmod{8m}$ with $n\bmod p$ a nonzero quadratic nonresidue.
Reciprocity gives $\chi_d(n)\chi_e(n)=-1$. Thus the absolute partial sums of the product character are bounded by $4de$.
For the four-factor convolution $\mathbf1*\chi_d*\chi_e*\chi_{de}$, suppose a prime has one character value equal to
$-1$. The four local values can then be paired into opposites. For a pair $(-b,b)$ the convolution coefficient of degree $j$
is $b^j\sum_{i=0}^j(-1)^i$. For odd $j$ it vanishes, and for even $j$ it is nonnegative.
If both character values are nonnegative, every term is nonnegative. Multiplicativity gives nonnegative coefficients at every integer.

## 20. A disk estimate uniform in the discriminant

Put $\varepsilon=1/131072$ and let $d$ range over positive squarefree integers congruent to two or three modulo four. We prove the existence, independently of $d$, of constants $c>0,D$ such that

<a id="eq-s20-1"></a>

$$
d\ge D\quad\Longrightarrow\quad L_d\,d^{2\varepsilon}\ge c. \tag{101}
$$

This gives the exponent needed in Section 19. The argument uses a disk centered at two with radius $3/2$ and one fixed real point near one.

### 20.1 Identifying the ordered limit with an analytic value

Write $B_\chi(x)=\sum_{n\le x}\chi(n)$. For a nonprincipal real character of period $q$ we have $|B_\chi(x)|\le\min(x,q)$. Partial summation gives

<a id="eq-s20-2"></a>

$$
L_\chi(s)=s\int_1^\infty B_\chi(x)x^{-s-1}\,dx . \tag{102}
$$

The integral converges uniformly on compact subsets of $\Re s>0$, defines a holomorphic function there, and agrees with the Dirichlet series on $\Re s>1$. At $s=1$ the boundary term in partial summation is $B_\chi(X)/X\to0$, so $L_{\chi_d}(1)=L_d$. The formal proof verifies the identity by an equivalent residue comparison. Put $A(X)=\sum_{n\le X}(\mathbf1*\chi)(n)$. Section 19 gives $A(X)/X\to L_d$. For $s>1$ multiply $s\int_1^\infty A(x)x^{-s-1}dx=\zeta(s)L_\chi(s)$ by $s-1$. Write $A(x)=x(L_d+o(1))$, discard a bounded initial interval, and bound the remaining integral by the supremum of the tail error. The left side tends to $L_d$. The right side tends to $L_\chi(1)$ since $\zeta$ has residue one at one. This also applies to the nonprincipal product character below.

On the positive real axis the integral is real. On $\Re s\ge1/2,\ |s|\le4$ it gives $|L_\chi(s)|\le 8q$. Furthermore, using $\min(x,q)\le q^\varepsilon x^{1-\varepsilon}$ at $s=1$ gives

<a id="eq-s20-3"></a>

$$
|L_\chi(1)|\le q^\varepsilon\int_1^\infty x^{-1-\varepsilon}dx
 =q^\varepsilon/\varepsilon . \tag{103}
$$

The nonnegative coefficients and the square subseries in Section 17.4 imply $L_d>0$. Lean uses mathlib's nonvanishing theorem at one for general nonprincipal Dirichlet characters and the nonnegative-mean limit of Section 19 to establish the sign.

### 20.2 Estimating the residue using nonnegative Taylor coefficients

Let $F(s)=\sum a_n n^{-s}$ converge absolutely for $\Re s>1$ with $a_n\ge0,\ a_1=1$. Suppose $P(s)=(s-1)F(s)$ extends holomorphically to a neighborhood of the closed disk above, with $P(1)=H\in\mathbb R$. Assume $|P|\le M$ both on the boundary circle and at one. The function

<a id="eq-s20-4"></a>

$$
G(s)=\frac{P(s)-P(1)}{s-1},\qquad G(1)=P'(1) \tag{104}
$$

is holomorphic in that neighborhood. The boundary circle has minimum distance $1/2$ from one, so $|G|\le4M$ on the circle. Put $b_j=\Re((-1)^jG^{(j)}(2)/j!)$. Cauchy's estimate gives $|b_j|\le4M/(3/2)^j$. Near two we have $F=G+H/(s-1)$, so

<a id="eq-s20-5"></a>

$$
b_j+H=\frac{1}{j!}\sum_{n\ge1}a_n n^{-2}(\log n)^j\ge0,
 \qquad b_0+H\ge1 . \tag{105}
$$

Absolute convergence on smaller half-planes within $\Re s>1$ justifies termwise differentiation. If $1<t\le9/8$ and $\Re P(2-t)\ge0$, then
$\Re G(2-t)\le H/(t-1)$. For $K\ge1$ the absolute Taylor tail is at most

<a id="eq-s20-6"></a>

$$
\sum_{j\ge K}4M\bigl(t/(3/2)\bigr)^j\le16M(3/4)^K. \tag{106}
$$

If this quantity is at most $1/2$, then

<a id="eq-s20-7"></a>

$$
1\le\sum_{j<K}(b_j+H)t^j
 \le \frac{H}{t-1}+\frac12+H\frac{t^K-1}{t-1}. \tag{107}
$$

Thus $H t^K\ge(t-1)/2>0$, which also proves positivity of the residue.

Suppose $M=Cd^2$ with fixed $C>0$ and take $j=\lfloor\log_2d\rfloor,\ u=2^j,\ K=32j$. We have $u\le d<2u$ and $(3/4)^{32}\le1/8$, so $16M(3/4)^K\le64C/u$. For $d\ge\max(2,\lceil256C\rceil)$ this is at most $1/2$. If also $t^{32\cdot131072}\le2$, then $(t^K)^{131072}\le u\le d$. The following estimate therefore applies to both character branches:

<a id="eq-residue-bound"></a>

$$
H\,d^\varepsilon\ \ge\ (t-1)/2 . \tag{108}
$$

### 20.3 Fixing a possible exception before varying the discriminant

Define $Z(s)=(s-1)\zeta(s)$ to have value one at one. By the integral representation in Section 17.4, $Z$ is holomorphic on a neighborhood of the closed disk, so one constant $Z_0\ge1$ bounds it on the boundary and at one. Since $Z(1)=1$, continuity gives a fixed $1<T\le9/8$ such that every $1\le t\le T$ satisfies $t^{32\cdot131072}\le2$ and $\Re Z(2-t)>0$.

If no character in this family has a real zero in $2-T\le s<1$, fix $t=T$. By $L_d>0$, real-valuedness and the intermediate value theorem, $L_{\chi_d}(2-T)>0$. Take $P=ZL_{\chi_d}$, giving $\Re P(2-T)\ge0$. The identity $\mathbf1*\chi_d=(D_2\mathbf1)*\rho_d$ of Section 19 shows that $F$ has nonnegative coefficients and first coefficient one. By Section 20.1 it suffices to take $M=32Z_0d^2$. In [(108)](#eq-residue-bound), $H=L_d$, so every sufficiently large $d$ satisfies $L_d d^{2\varepsilon}\ge(T-1)/2$.

If there is a zero, fix one parameter $e$ and one $1<t\le T$ with $L_{\chi_e}(2-t)=0$. Henceforth take $d>2e$. By Section 19, $\chi_{de}=\chi_d\chi_e$ is nonprincipal and real with period dividing $4de$, even when $de$ has square factors. Put

<a id="eq-s20-9"></a>

$$
P=ZL_{\chi_d}L_{\chi_e}L_{\chi_{de}} . \tag{109}
$$

The four-factor Dirichlet convolution is nonnegative by Section 19, and $P(2-t)=0$. The three character functions have absolute values at most $32d,32e,32de$, respectively, on the boundary and at one. Thus in [(108)](#eq-residue-bound) we may take $M=Cd^2,\ C=32^3Z_0e^2$, obtaining

<a id="eq-s20-10"></a>

$$
(t-1)/2\le L_d L_e L_{\chi_{de}}(1)d^\varepsilon. \tag{110}
$$

On the other hand $|L_{\chi_{de}}(1)|\le B d^\varepsilon$, where $B=(4e)^\varepsilon/\varepsilon$. Consequently

<a id="eq-s20-11"></a>

$$
L_d d^{2\varepsilon}\ge \frac{t-1}{2L_eB}>0 . \tag{111}
$$

Here $e,t,L_e,B,C$ are all fixed before the universal quantifier on $d$. Raising the threshold to the maximum of $2e+1$ and the threshold of [(108)](#eq-residue-bound) gives one constant and one threshold for the family.

### 20.4 Bounded representations for all sufficiently large integers

Since $2\varepsilon=1/65536$, substituting these $c,D$ in Section 19 gives, for every sufficiently large relevant $d$, some $X\ge d$ with $X^{32768}\le d\,S_d(X)^{32768}$. In the source this is the theorem `arbitrary_scale_density`. Section 18.6 rounds the scale up to $dT^2$. Section 18.1 gives a lower bound for the number of reduced states incompatible with the missed-word upper bound in Section 18.5. Section 16 constructs an integral representation from the hit, and Sections 8 and 9 cover square multiples and the finitely many small squarefree kernels. This proves

<a id="eq-s20-12"></a>

$$
\exists N\in\mathbb Z\quad \forall n\in\mathbb Z,\quad n\ge N
 \ \Longrightarrow\
 \exists x,y,z\in\mathbb Z,\quad
 n=x^2+y^2-z^2,\qquad \max\{x^2,y^2,z^2\}\le n . \tag{112}
$$

The Lean theorem `Erdos1148.erdos1148` has this type after unfolding `Statement` and `Represented`.

## Acknowledgments

The author used GPT-6.2 Astra to explore proof strategies, develop the Lean formalization, and prepare the manuscript.

## References

**[Ch]** P. Chojecki, Bounded Representations by $x^2+y^2-z^2$ (March 16, 2026). [Source](https://www.ulam.ai/research/erdos1148-full.pdf)

**[ELMV]** M. Einsiedler, E. Lindenstrauss, P. Michel and A. Venkatesh, The distribution of closed geodesics on the modular surface, and Duke’s theorem, Enseign. Math. 58 (2012), 249–313. [Source](https://doi.org/10.4171/LEM/58-3-2)

**[Lean]** B. Alexeev, lean-proofs, unconditional Lean formalization of Erdős Problem 1148, commit 1268917. [Source](https://github.com/plby/lean-proofs/blob/1268917deaaaa0d674f651287027baa26cea9920/src/latest/ErdosProblems/Erdos1148.lean#L238)
