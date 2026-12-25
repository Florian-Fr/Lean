module

public import SignRank.Defs
public import SignRank.Background
public import SignRank.MainLemma
public import SignRank.Universality
public import SignRank.VC
public import SignRank.GHDUpper
public import SignRank.Rips
public import SignRank.GHD
public import SignRank.GHDLogBound
public import SignRank.Subcomplex
public import SignRank.Height
public import SignRank.Hadamard
public import SignRank.Random
public import SignRank.SignComplex
public import SignRank.ChainHeight
public import SignRank.IndexBounds
public import SignRank.ProjectivePlane
public import SignRank.Warren
public import SignRank.PlaneSignRank
public import SignRank.VCvsCoindex
public import SignRank.Questions
public import SignRank.FLM
public import SignRank.OrderTypes

/-!
# A ℤ₂–topological framework for sign-rank lower bounds

The formalization of arXiv:2604.01510 (F. Frick, K. Hosseini, A. Vasileuski): the sign complex of
a partial sign matrix and its linear index (Lemma 1, Corollary 2), free ℤ/2-complexes as sign
complexes (Lemmas 10, 15, Claim 24), VC dimension and crosspolytopes (Definition 25, Theorem 26,
Proposition 6, the chain (3)), Gap Hamming Distance: the upper bound (Fact 16), the Vietoris–Rips
complexes of the Hamming cube (Definition 19, Lemma 18, Theorem 21, Claim 23) and the lower bounds
(Theorem 17, Lemma 20, Lemma 5, Theorems 4 and 3), the highly connected subcomplex of Lemma 22
with Björner's connectivity nerve lemma (Lemma 14), the index bound by the chain height and its
applications to random matrices and the Hadamard matrix (Theorem 27, Lemmas 28, 30, 31,
Theorems 29, 32), the index of complexes whose facets meet in at most one vertex (Lemma 35, the
index half of Proposition 34), Proposition 8, the questions of Section 7, and the
Figiel–Lindenstrauss–Milman theorem (Theorem 38).
-/
