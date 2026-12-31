# Degrees of Isaacs partial characters: pi-length and pi-solvability

Cyrus White (whiteshade15)

For a finite pi-separable group G, let cd_pi(G) be the set of degrees of its irreducible Isaacs pi-partial characters.
[PROOF.md](PROOF.md) answers "yes" to Questions 5.1 and 5.2 of K. Dastouri and M. Ghasemi, [arXiv:2612.07769](https://arxiv.org/abs/2612.07769):

- 5.1: if |cd_pi(G)| <= 3, then G is pi-solvable (uses the classification of finite simple groups through a cited theorem);
- 5.2: the pi-length of G is at most |cd_pi(G)|.

## Read this first

- The proof was written and reviewed with AI. No human expert has read it, and there is no Lean proof.
- Question 5.2 was already known for pi = {p} (Grittini, 2020) and follows for pi = p' from a theorem of Isaacs (1992).
- Novelty of the rest is assumed, not established. Some on-topic sources could not be read; they are listed at the end of PROOF.md.
- The most fragile point is Step 4 of Theorem C, which relies on a published theorem on degree graphs of simple groups.

## Programs

`verify.g` and `relecteur.g` are two separately written GAP programs that test the statements on small groups.
They found no exception. They are checks, not part of the proof. The comments in `relecteur.g` are in French.

- `gap -q verify.g` (about one minute): groups of order 6 to 60, exact arithmetic. Expected line:
  `pairs (G,pi): 478  failures: 0  equalities l=|cd|>=2: 3  largest l there: 2`.
- `gap -q -c 'BLOC:="small";;NMAX:=100;;' relecteur.g`: groups of order 6 to 100; all `fail...` and `...bad` counters should be 0.

Longer runs: set `LO`, `HI`, `RES`, `MD` for the first program, and the blocks listed at the top of the second.
