module

public import TopComb.Index.Dihedral.Homotopy

@[expose] public section

/-!
# Homotopies on the non-free part of the dihedral join

`IsJoinHomotopy` records the equivariant homotopy used in the two cell-degree arguments for
arXiv:1509.02959 and arXiv:2210.15423: its endpoint maps are the joined reference and test maps,
and it avoids zero on the non-free part of the join. The shielded homotopy supplies one such
homotopy; the conditions also permit the construction of Proposition 5.3 and Remark 5.4 of
arXiv:2210.15423 by homotopy in the swap-fixed representation.
-/

noncomputable section

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- The endpoint, equivariance and nonvanishing properties of the join homotopy used in the
relative obstruction argument of arXiv:1509.02959, Section 4. -/
structure IsJoinHomotopy (φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ)
    (ψ G : Pt n → Fin 2 → Fin e → ℝ) (H : ℝ × Amb n → Tgt m e) : Prop where
  continuous : Continuous H
  equivariant : (dihedralAct n m e).Equivariant H
  at_zero : ∀ z, H (0, z) = joinMap φ ψ z
  at_one : ∀ z, H (1, z) = joinMap F G z
  nonfree : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ∀ {z : Amb n},
    ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 →
    (z 0 = 0 ∨ z 1 = 0 ∨ z 1 = z 0 ∨ z 1 = -z 0) → H (t, z) ≠ 0

/-- The shielded path gives the join homotopy of the relative obstruction argument in
arXiv:1509.02959, Section 4. -/
theorem isJoinHomotopy_shielded {φ F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {ψ G : Pt n → Fin 2 → Fin e → ℝ} (hm : 0 < m) (hφ : IsD4Map φ ψ)
    (hFG : IsD4Map F G) (hφs : IsShielded φ) (hFs : IsShielded F)
    (hφd : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet φ ψ)
    (hF0 : ∀ x : Pt n, x 1 = x 0 → x ∉ zeroSet F G) :
    IsJoinHomotopy φ F ψ G (homotopy φ F ψ G) where
  continuous := continuous_homotopy hφ hFG
  equivariant := homotopy_equivariant hφ hFG
  at_zero := homotopy_zero φ F ψ G
  at_one := homotopy_one φ F ψ G
  nonfree := homotopy_ne_zero_of_not_free hm hφ hFG hφs hFs hφd hF0

end TopComb.Dihedral
