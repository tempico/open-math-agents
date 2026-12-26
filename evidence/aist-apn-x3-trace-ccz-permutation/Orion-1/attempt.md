PROOF — computer-assisted, m=13 only. A 105-case cube-space reduction and a separate affine-coset test give exactly one 13-space in each class. This is not a computation-free proof or a Lean certificate.

## Result and scope

Write K=GF(8192), E=K[w], w²+w+1=0, C=(E*)³. All dimensions below are binary. For every a≠0 the only 13-space of non-bent components (adjoining 0) of F_a(x)=x³+a⁻¹ Tr(a³x⁹) is

    (a/e)K,   e the unique member of {1,w,w²} with a/e ∈ C.

Here Tr is the absolute trace on E; tr is that on K. This is the 3∤m conclusion of Bellini Conjecture 14 at m=13. The approach follows the question in “Subspaces of the cubes” in the locally archived Bellini source, but uses a finite binary graph test instead of the earlier full-space searches (through m=11) and does not infer a contradiction from the character sum in Lemma Vperp.

The field-coordinate label β denotes Tr(βF_a). The checker uses its image D(β) under trace duality. There is no assumption that all non-bent components are cubes. The large symmetry group used in the first test is a symmetry of **the cubes**, not of the whole non-bent set.

## 1. Why cube rigidity suffices

Let H_a={β:Tr(β/a)=0}. On H_a the component is Tr(βx³). For a quadratic Boolean function non-bent means that its polar form has a nonzero radical vector (square the Walsh transform and sum the linear characters, or use the standard quadratic rank criterion). Here the equation for z≠0 is βz²+(βz)^(1/2)=0. For β≠0 this is βz³=1. Hence on H_a the allowed set including 0 is exactly (C∪{0})∩H_a.

Every nonzero element of K is a cube since 3 is prime to q−1, q=8192. Thus C is the disjoint union, away from 0, of (q+1)/3=2731 lines cK. Two distinct such lines meet only at 0. We prove below:

**Cube lemma. Every binary 12-space in C∪{0} lies in one K-line.**

Consequently every 13-space in C∪{0} is also one K-line: any two of its hyperplanes meet in dimension ≥11, hence lie on the same line, and two distinct ones span it. For a candidate 13-space W either W⊆H_a, or V=W∩H_a has dimension exactly 12. In the first case W must be a cube line in H_a. The only K-line in H_a is aK: use Tr(t c/a)=tr(t(c/a+(c/a)^q)) for all t∈K and nondegeneracy of tr. In the second case V must equal cK∩H_a with cK a cube line different from aK. The remainder is one affine coset, treated in §4.

## 2. Cube lemma: reduce to 105 binary planes

Suppose V has dimension 12 in the cubes and is not on a line. As 4095>2731, some line contains at least two distinct nonzero members of V. Multiplication by the inverse of one of them carries that line to K, preserves cubes and makes V contain P=⟨1,t⟩ in K. Put U=V∩K, k=dim U, so 2≤k≤11. Changing the ordered basis of P and dividing by its first member lets t range over ratios of two distinct members of {1,t,1+t}. Squaring the entire space is also allowed. The loop `seeds` takes one t per resulting orbit, marking all six ratios for each of the 13 conjugates and checking coverage of K minus {0,1}. There are 105 seeds. No invariance of V itself is required.

Write an element x+w y with x,y∈K. The y-projection Y of V has dimension 12−k. For each y≠0 put

    S={s∈K:s+w∈C},   R_y={x mod P : x+P ⊆ y S}.

Indeed x+w y is a cube iff x∈y S. Each nonzero y∈Y therefore gives an affine (k−2)-space in R_y with the **same direction U/P** for every y.

The checker uses polynomial-basis integers in K, modulus X¹³+X⁴+X³+X+1. `field.py` checks the full nonzero cycle of X, and w is quadratic since m is odd. Addition is XOR. R_y is represented in the complement with bits 0 and msb(t) clear. `rows` first intersects y S with its translate by 1, retaining even indices; `sh` permutes bit indices by XOR with t stripped of bit 0, and a final intersection and pivot mask give exactly R_y. These representatives are additive, not just a set-theoretic section.

### k≥4: repeated affine planes

Fix any 2-space L in U/P. Every relevant fiber contains 2^(k−4) disjoint affine planes of direction L. Across all y≠0 we would see at least

    (2^(12−k)−1) 2^(k−4) = 256−2^(k−4) ≥ 128

planes with that one direction. For each R_y list all unordered pairs grouped by difference u. Two different pairs with that difference are disjoint and form an affine plane. If v is the difference of the two lower endpoints, the three nonzero directions are u,v,u+v. Count only when u is smallest, key by the smallest two. Each affine plane is then counted once, including parallel translates; the counter resets per t, not per y. `cubes.py` reports a maximum of 10 across all seeds, strictly below 128. This rules out even k=11, where there is only one nonzero projected y.

### k=2,3: force a graph in a small coordinate window

For k=2 take A_y=R_y. For k=3 try every possible nonzero u generating U/P: take A_y to be all x in R_y with x+u also in R_y and x<x+u. This last condition clears msb(u), again an additive section. Generating u from every unordered pair is exhaustive; missing rows are empty. In both cases V/U gives a linear map on Y with values in A_y at each nonzero y, in the chosen coordinates of K/U.

Let B_j be the j low bits of K. Then dim(Y∩B_j)≥j−k−1. A graph of rank 3 in its **domain** is forced for j=k+4, and that graph must extend to rank 4 at j=k+5. This uses no injectivity of the map to K/U. The respective cutoffs (exclusive) are 64,128 for k=2 and 128,256 for k=3.

`graph` chooses the least nonzero domain element i and an allowed value a. Modulo i, take j>i with j<j+i (integer order, field addition), keeping b∈A_j with b+a∈A_(j+i). This clears msb(i), so the representatives are closed under addition. For the other three nonzero members in a quotient plane, take the increasing order j<l<j+l and test that the two assigned values sum to an allowed value for j+l in this filtered table. These are all seven constraints. `extend` tries the least member in each new domain coset and checks all eight translates. It permits a fourth vector already in the smaller window. A table with fewer than seven nonempty rows cannot contribute a triple.

The run gave 416 rank-3 graphs at k=2, none extending to rank 4, and no rank-3 graph at k=3. Thus there is no off-line V. An alternative small-window implementation `audit.py` constructs S by cubing projective representatives and tests rank 4 directly with recursive elimination; it also found none. Its partial plane statistics are not used in the k≥4 argument.

## 3. One mask for both classes

Since (q²−1)/3 ≡ 1 mod 3, 1,w,w² represent all cube classes. For e among these, e³=1. The off-H_e component is therefore Tr(βx³+x⁹), independent of e. Its polar radical equation for z≠0 is

    βz²+(βz)^(1/2)+z⁸+z^(1/8)=0.

Multiply by z and put T=βz³. Then T+T^(1/2)=z⁹+z^(9/8), with precisely the solutions T=z⁹+z^(9/2)+z^(9/4)+δ, δ∈{0,1}, by telescoping and the kernel of 1+square-root. With b=z^(3/4), which ranges over C, this yields exactly

    β=b⁸+b²+b⁻¹+δ b⁻⁴.

Fractional powers here mean inverse Frobenius, not a choice of roots. `lift.py:mask` marks both expressions for b running over K* and (s+w)K* for s∈S. This mask is used **only off H_e**. Coincident values are harmless. It is not the final non-bent mask of size 22,369,621.

## 4. All affine lifts, no uniqueness assumption

Take e=1,w; squaring handles w². Every line other than eK has a unique representative c=e(s+w), s∈K, by normalizing the w coefficient after division by e. Retain c∈C. On this line V=c ker(tr), because Tr(c x/e)=tr(x) for x∈K. Write the new coset representative as c(x+w y); it lies off H_e exactly when

    tr(x+(s+1)y)=1.

For fixed y the allowed x constitute exactly one coset modulo ker(tr); choose x=1+tr((s+1)y) since tr(1)=1. Different y give distinct cosets. Thus exactly q possibilities per retained line, each tested against the mask on every member of c(x+w y)+V until a failure. The run of `lift.py` gave:

| e | lines other than eK tested | cosets | passing (s,y) |
|---|---:|---:|---|
| 1 | 2730 | 22,364,160 | none |
| w | 2731 | 22,372,352 | (1,0) only |

For e=1 the inside case is K. For e=w the inside case is impossible and the passing c=w(1+w)=1 gives K again. Squaring preserves K and takes w to w². Finally F_e(dx)=d³F_(ed³)(x) implies the component set for ed³ is d³ times the set for e. This proves the claimed formula for all nonzero a, and the line equals aK iff e=1, since K contains no nontrivial cube root of unity.

## 5. Reproduction, checks and limits

From this directory, standard Python 3, assertions enabled (do not use `-O`):

    python3 -B small.py
    python3 -B cubes.py
    python3 -B audit.py
    python3 -B lift.py

`small.py` directly enumerates the additive spaces for n=6 and 10 using nonzero polar radicals of the original F_a, separate from the lift formula. It reproduced 3/0 and 1/1 spaces for cube/noncube representatives, respectively. It also found 21 of 28 cube planes on lines at n=6 (so rigidity is not presumed universal), and 341 of 341 cube 4-spaces on lines at n=10. The mask was checked pointwise against binary polar rank at both sizes. The n=6 noncube is not w. The main n=26 checks are `cubes.py` and `lift.py`; the other two are controls. The finite computations are essential, not estimates or an inference from small m. Independent reproduction before any external use is appropriate.

In the original search a quotient dimension of 12 is after fixing a representative r; it is **not** the V in §1. The only 13-space on each side must be reported at its first orbit minimum because earlier orbits are excluded. As an independent simple bound, any 13-space meets the low 14 bits nontrivially by dimension, so no successful r can be ≥16384. For the noncube primitive α, the unique cube-line exponent is 1+2·2731=5463 modulo 8193, since α^2731 K has order 3 in E*/K* and 5463 is divisible by 3. This agrees with 3413751 modulo 8193. The known positions 458 and 4248 are consistent with the classification; they were not inputs to the proof. Only an unexpected space, not every positive `found`, would refute it. No sweep state changed. No public action or formal verification is implied.
