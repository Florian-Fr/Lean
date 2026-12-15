module

public import TopComb.Index.BorsukDegree

@[expose] public section

/-!
# Borsuk's theorem: odd self-maps of spheres have odd degree

Theorem 2.1(b) of arXiv:2309.14539, from the library form
`TopComb.BorsukDegree.odd_sphereDegree_of_odd` of Borsuk's odd-degree theorem.
-/

noncomputable section

open TopComb TopComb.Examples

namespace ColorfulBU

/-- Theorem 2.1(b) of arXiv:2309.14539: every continuous odd map `f : Sᵈ → Sᵈ`
(`f (−x) = −f x`) has odd degree. -/
theorem theorem_2_1_b {d : ℕ} (f : C(Sphere d, Sphere d)) (hf : ∀ x, f (-x) = -f x) :
    Odd f.sphereDegree :=
  BorsukDegree.odd_sphereDegree_of_odd f hf

end ColorfulBU
