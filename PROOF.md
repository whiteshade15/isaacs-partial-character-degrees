# Degrees of Isaacs partial characters: pi-length and pi-solvability

Answers to Questions 5.1 and 5.2 of K. Dastouri and M. Ghasemi, *Groups with two distinct
irreducible Isaacs pi-partial character degrees*, arXiv:2612.07769v1 (4 Dec 2026).

All groups are finite, pi is a set of primes, G is pi-separable. G^0 is the set of pi-elements.
A pi-partial character is the restriction psi^0 to G^0 of an ordinary character psi; I_pi(G) is the
set of those that are not sums of two pi-partial characters; cd_pi(G) is the set of their degrees.
G is pi-solvable if each chief factor is a pi'-group or a p-group with p in pi.
l_pi(G) is the least number of pi-factors in a normal series with pi- and pi'-factors.
O_{pi'pi}(G) is defined by O_{pi'pi}(G)/O_{pi'}(G) = O_pi(G/O_{pi'}(G)).

## Results

**Theorem A.** Let Gbar = G/O_{pi'pi}(G). If Gbar is not trivial, then max cd_pi(Gbar) < max cd_pi(G).

**Corollary B (Question 5.2: yes).** l_pi(G) <= |cd_pi(G)|. If the upper series 1 <= O_{pi'}(G) <= O_{pi'pi}(G) <= ...
reaches G at a non-trivial pi'-step, then even l_pi(G) <= |cd_pi(G)| - 1.

**Theorem C (Question 5.1: yes).** If |cd_pi(G)| <= 3, then G is pi-solvable.

Theorem A and Corollary B do not use the classification of finite simple groups, but they use the odd order
theorem (conjugacy of complements, and (F6), when neither group is assumed solvable). Theorem C uses the classification,
through one published theorem on degree graphs of simple groups. A_5 with pi = {2,3,5} shows that
3 cannot be replaced by 4 in Theorem C.

## Facts used

(F1) I_pi(G) is a basis of the class functions on G^0, so |I_pi(G)| is the number of classes of
pi-elements, and every pi-partial character is a unique non-negative integer combination of I_pi(G)
[Isaacs, Characters of Solvable Groups, Ch. 3]. "Constituent" refers to this decomposition. Restriction
to a subgroup, and induction, take pi-partial characters to pi-partial characters and commute with
psi -> psi^0; Mackey's formula therefore holds.

(F2) If G is a pi-group, I_pi(G) = Irr(G).

(F3) If N is normal in G, inflation embeds I_pi(G/N) in I_pi(G): the canonical lifts satisfy
B_pi(G/N) = {chi in B_pi(G) : N <= ker(chi)} [M. L. Lewis, B_pi-characters and quotients, Int. J. Group Theory 8 (2019)
25-28, arXiv:1609.02029, Theorem 1], and every pi-element of G/N lifts to a pi-element of G. (Checked by computer,
modulo a prime, on 121166 triples (G,pi,N) without exception.) If N is a pi'-group, it is a
bijection: G and G/N have the same number of classes of pi-elements (Schur-Zassenhaus), so (F1)
applies.

(F4) Clifford. Let N be normal in G, eta in I_pi(G). Then eta_N = e(theta_1+...+theta_t), a G-orbit in
I_pi(N), and eta(1)/theta_1(1) = et divides |G:N|. If T is the stabilizer of theta in G, induction is
a bijection I_pi(T|theta) -> I_pi(G|theta). [Isaacs, loc. cit., Cor. 5.7 and Thm 5.11, as quoted in the
source article.]

(F5) If G is pi-separable, O_{pi'}(G) = 1, then C_G(O_pi(G)) <= O_pi(G) (Hall-Higman).

(F6) Coprime action (one of the two groups is solvable in each use below): if a group K acts on F by
automorphisms, (|K|,|F|) = 1, then [F,K,K] = [F,K]; for K cyclic, every K-invariant class of
F meets C_F(K) (Glauberman); and the numbers of K-invariant classes and of K-invariant irreducible
characters are equal for K cyclic (Brauer).

## Proof of Theorem A

By (F3) we may assume O_{pi'}(G) = 1. Put F = O_pi(G); G is not equal to F. As G is pi-separable and
O_pi(G/F) = 1, the group U/F = O_{pi'}(G/F) is not trivial. Let K be a Hall pi'-subgroup of U, so
U = FK, F and K meet trivially, K is not 1. By Schur-Zassenhaus and the Frattini argument G = FH with H = N_G(K).
Put C = F ∩ H. Then [C,K] <= F ∩ K = 1, so C = C_F(K).

Let b = max cd_pi(G/F) and suppose, for a contradiction, that every member of I_pi(G) has degree <= b.
Choose chi in Irr(G/F) with chi^0 in I_pi(G/F) and chi(1) = b, and view chi as a character of G.
Let thetahat = chi_H and theta = thetahat^0. Since H maps onto G/F with kernel C, theta is
the inflation of an element of I_pi(H/C); so theta is in I_pi(H), and C lies in the kernel of thetahat.

*Step 1. C is normal in G, and C <= ker(lambda) for every constituent lambda of (1_C)^F.*
As G = FH, Mackey gives (thetahat^G)_F = (thetahat_C)^F = b (1_C)^F. Let lambda be an irreducible constituent of
(1_C)^F. Some irreducible constituent psi of thetahat^G lies over lambda. By Frobenius reciprocity
thetahat is a constituent of psi_H, so theta is a constituent of (psi^0)_H; hence there is a constituent eta in
I_pi(G) of psi^0 such that theta is a constituent of eta_H. Then b >= eta(1) >= theta(1) = b, so eta_H = theta.
Because F is a pi-group, eta_F is a part of psi_F, so its constituents are G-conjugates of lambda, and by
Clifford all of them occur, lambda included. But eta_C = theta_C = b 1_C. So C <= ker(lambda).
The intersection of the kernels of the constituents lambda is the core of C in F; hence C is normal in F.
C is also normal in H, because F is. So C is normal in G = FH.

*Step 2. K acts non-trivially on E = F/C, and some lambda in Irr(E) is not K-invariant.*
If K centralized F/C, then [F,K] <= C, [F,K,K] = 1, so [F,K] = 1 by (F6), and K <= C_G(F) <= F by (F5),
a contradiction. So some k in K acts non-trivially on E. If k fixed every member of Irr(E), it would fix
every class of E, every class of E would meet C_E(k), and E would be the union of the conjugates of
C_E(k), so C_E(k) = E, a contradiction.

*Step 3. Contradiction.* Fix lambda as in Step 2 and regard it as a character of F with C in its kernel;
it is a constituent of (1_C)^F. Let eta be as in Step 1 for lambda: eta in I_pi(G|lambda), eta_H = theta.
Let S be the stabilizer of lambda in G and T = S ∩ H, so S = FT. By (F4) eta = gamma^G with gamma in I_pi(S|lambda).
Since G = SH, Mackey gives theta = eta_H = (gamma_T)^H. As theta is irreducible, gamma_T is in I_pi(T), and
delta = (gamma_T)^{TK} is in I_pi(TK) (K is normal in H). K is a normal pi'-subgroup of TK, so
by (F3) delta is inflated from TK/K. As T maps onto TK/K, delta_T is irreducible. By Mackey gamma_T
is a constituent of delta_T, so delta_T = gamma_T and |TK:T| = 1. So K <= T <= S and K fixes lambda, contrary to the choice of
lambda. QED

## Proof of Corollary B

Induction on |G|. Let Gbar = G/O_{pi'pi}(G). If Gbar = 1 then l_pi(G) <= 1 <= |cd_pi(G)|. Otherwise cd_pi(Gbar) is
contained in cd_pi(G) and by Theorem A misses its maximum, so |cd_pi(Gbar)| <= |cd_pi(G)| - 1.
A series for Gbar extends by O_{pi'pi}(G) with one more pi-factor, so
l_pi(G) <= l_pi(Gbar) + 1 <= |cd_pi(Gbar)| + 1 <= |cd_pi(G)|.

For the second statement put Q_0 = G and Q_{i+1} = Q_i/O_{pi'pi}(Q_i), and let Q_n be the last non-trivial
quotient. Then Q_i is the quotient of G by the 2i-th term of the upper series. By hypothesis Q_n is a non-trivial pi'-group, so l_pi(Q_n) = 0 = |cd_pi(Q_n)| - 1. For i < n, going from
Q_{i+1} to Q_i adds at most 1 to l_pi, and at least 1 to |cd_pi| by (F3) and Theorem A. Hence l_pi(G) <= |cd_pi(G)| - 1. QED

## Proof of Theorem C

Suppose G is pi-separable, |cd_pi(G)| <= 3, and G is not pi-solvable. Then G has a non-abelian chief
factor A/B that is a pi-group. Put X = G/C_G(A/B). Then cd_pi(X) is contained in cd_pi(G), and X has a normal subgroup
N isomorphic to A/B with N = S^k, S non-abelian simple, N minimal normal in X, C_X(N) = 1. N is a pi-group, so
I_pi(N) = Irr(N). Let D be the set of degrees of the eta in I_pi(X) lying over some non-trivial theta in Irr(N).
N is perfect, so theta(1) > 1 for such theta, theta(1) divides eta(1), and 1 is not in D. So |D| <= 2.

*Step 1. For every prime p dividing |N| some element of D is not divisible by p.*
Let R be a Sylow p-subgroup of X. R permutes the set of theta in Irr(N) with p not dividing theta(1), and the sum of
theta(1)^2 over this set is congruent to |N| = 0 mod p. The orbits of size divisible by p contribute 0,
the trivial character contributes 1, so there is a non-trivial R-invariant theta with p not dividing theta(1).
N is perfect, so det(theta) = 1, and theta extends to a character thetatilde of NR [Isaacs, Character Theory, Cor. 8.16 / 6.28].
The degree |X:NR| theta(1) of thetatilde^X is prime to p, so (thetatilde^X)^0 has a constituent eta in I_pi(X) of degree
prime to p, and eta lies over a conjugate of theta.

*Step 2. D = {a,b}, where no prime divisor of |N| divides both a and b, and each theta(1) (theta non-trivial in Irr(N))
divides exactly one of a and b.* If D = {a}, take theta non-trivial and a prime p dividing theta(1); p divides |N| and a, against Step 1.
So D = {a,b}, and the rest is Step 1 and the divisibility theta(1) | eta(1), as theta(1) > 1 divides |N|.

*Step 3. k = 1.* Suppose k >= 2. For alpha non-trivial in Irr(S), alpha(1) is the degree of alpha x 1 x ... x 1, so it divides
exactly one of a, b. By Step 2 (D contains both a and b) there are theta over which a and b occur; a non-trivial factor of such a theta
shows that both cases occur in Irr(S). If alpha(1) | a and beta(1) | b, the degree of alpha x beta x 1 x ... x 1 divides a or b,
so beta(1) | a or alpha(1) | b, a contradiction.

*Step 4. S = PSL_2(q), q >= 4.* The degree graph of S has as vertices the primes dividing some degree in cd(S), two being joined if their product
divides a degree. By Step 2 every prime vertex divides exactly one of a, b, adjacent primes divide the same one, and both occur. So the graph is
disconnected, and S is isomorphic to PSL_2(q) for a prime power q >= 4 [M. L. Lewis and D. L. White, J. Algebra 266 (2003), Theorem 2.1; corrigendum J. Algebra 290 (2005) 594-598, not opened; D. L. White, Degree graphs of simple groups,
Rocky Mountain J. Math. 39 (2009); read as Theorem 3.4(c) of arXiv:2207.10119, the originals were not opened].

*Step 5. Contradiction.* We may take q >= 7 or q = 4, as PSL_2(5) = PSL_2(4). Then S has irreducible characters of degrees q, q-1 and q+1.
X embeds in PGammaL_2(q), which is 2-transitive on the q+1 points of the projective line, S too; so the character of degree q
of S extends to X, and the extension restricts to an element of I_pi(X) of degree q in D. Say a = q. As q-1 > 1 and q+1 do not divide q, both divide b.
Take eta over a theta of degree q-1. Its degree is not q, so b = eta(1) = m(q-1), where m divides |X:S| by (F4), and |X:S| divides d f
with q = r^f, r prime, d = gcd(2,q-1). As q+1 divides m(q-1) and gcd(q+1,q-1) = d, (q+1)/d divides m, so q+1 <= d^2 f.
For d = 1: 2^f + 1 <= f, false. For d = 2: r^f + 1 <= 4f with r odd: f = 1 gives q <= 3; f = 2 gives q <= 7 but q >= 9; for f >= 3, 3^f + 1 > 4f. Contradiction. QED

## Prior work and limits

- Question 5.2 was known for pi = {p}: N. Grittini, J. Algebra 544 (2020), as stated in the source article.
- For pi = p' it follows from I. M. Isaacs, *Number of modular character degrees and lengths for solvable groups*,
  J. Algebra 148 (1992) 264-273, Theorem C (read only through a poor automatic text extraction). Its Theorem D is
  a modular relative of Theorem A.
- Theorem C is an analogue of Theorem B of Isaacs and Knutson (arXiv:math/9702233); Steps 1-3 follow their argument.
- Frattini, Mackey and a maximal degree are already combined in Isaacs-Knutson, Theorem 4.1 (a variation on Isaacs,
  Character Theory, Theorem 12.19), and, with the maximal pi-part of the degrees, in K. Dastouri, arXiv:2612.06490,
  Lemma 3.1, for a normal pi-subgroup. Their Corollary 4.3 and Lemma 3.4, where the maximum drops modulo the Fitting
  subgroup, are relatives of Theorem A.
- Not read: Cazzola's papers on partial character degrees and length of soluble groups (1998-1999, titles only);
  Zenodo record 25032973, "Partial-character degree data and group structure" (He, 2026), whose title is on this subject
  and which Zenodo deleted on 18 Dec 2026;
  two reports of 25 Dec 2026 in the GitHub repository rharriszzz/ai-works, which cite arXiv:2612.07769.
  MathSciNet and zbMATH were not searched. Novelty is therefore assumed, not established.
- Computer checks (GAP): 38866 pairs (group, pi) by a second, independent program, with ranks computed modulo a prime
  (recomputed exactly on 1736 of them), no exception. They do not prove anything
  in general. No group with l_pi = |cd_pi| = 3 was found, so sharpness of Corollary B beyond 2 is open here.
- Proof written and reviewed with AI (two separate AI reviews, the second limited to later changes; no serious mathematical error found); no human expert has read it. No Lean proof.
