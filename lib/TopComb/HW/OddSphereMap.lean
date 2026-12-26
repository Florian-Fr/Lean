module

public import TopComb.HW.Statement
public import TopComb.Index.Invariants
public import TopComb.Index.OddSphereMap

/-!
# Odd maps on the configuration space of two points

`HW.OddSphereMap X d` says that there is a continuous map `Conf₂ X → S^{d-1}` that is odd for the
exchange of the two points. It is the case of the configuration space `Conf₂ X`, with the exchange
as involution, of the general notion `OddSphereMap τ d` for a space with an involution `τ`
(`HW.oddSphereMap_iff`). For `d = n + 1` it says that the ℤ/2-index of `Conf₂ X` is at most `n`
(`HW.oddSphereMap_succ_iff_indexLE`, `HW.oddSphereMap_succ_iff_ind_le`), and for `d = 0` that `X`
has at most one point (`HW.oddSphereMap_zero_iff`).
-/

public section

namespace TopComb.HW

variable {X : Type*} [TopologicalSpace X]

/-- An odd map `Conf₂ X → S^{d-1}` for the exchange of the two points is an odd map for the
involution `Conf₂.swap` of the space `Conf₂ X`. -/
theorem oddSphereMap_iff {d : ℕ} :
    HW.OddSphereMap X d ↔ TopComb.OddSphereMap (Conf₂.swap (X := X)) d := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨⟨fun z => g z, continuous_subtype_val.comp g.continuous⟩,
      fun z => mem_sphere_zero_iff_norm.1 (g z).2, fun z => congrArg Subtype.val (hg z)⟩
  · rintro ⟨u, hu, ho⟩
    exact ⟨⟨fun z => ⟨u z, mem_sphere_zero_iff_norm.2 (hu z)⟩, u.continuous.subtype_mk _⟩,
      fun z => Subtype.ext (ho z)⟩

/-- There is an odd map `Conf₂ X → Sⁿ` exactly when the ℤ/2-index of `Conf₂ X`, in the form of the
predicate for involutions, is at most `n`. -/
theorem oddSphereMap_succ_iff_indexLE {n : ℕ} :
    HW.OddSphereMap X (n + 1) ↔ IndexLE (Conf₂.swap (X := X)) n :=
  oddSphereMap_iff.trans TopComb.oddSphereMap_succ_iff

/-- There is an odd map `Conf₂ X → Sⁿ` exactly when `ind (Conf₂ X) ≤ n`, for the action of `ℤˣ` in
which `-1` exchanges the two points. -/
theorem oddSphereMap_succ_iff_ind_le {n : ℕ} :
    letI := Z2.ofInvolution (Conf₂.swap (X := X)) (Conf₂.swap_involutive X)
    HW.OddSphereMap X (n + 1) ↔ Z2.ind (Conf₂ X) ≤ n := by
  let := Z2.ofInvolution (Conf₂.swap (X := X)) (Conf₂.swap_involutive X)
  rw [oddSphereMap_succ_iff_indexLE, Z2.ind_le_iff, Z2.indexLE_ofInvolution_iff]

/-- There is an odd map from `Conf₂ X` to the empty sphere exactly when `X` has at most one
point. -/
theorem oddSphereMap_zero_iff : HW.OddSphereMap X 0 ↔ Subsingleton X := by
  rw [oddSphereMap_iff, TopComb.oddSphereMap_zero_iff]
  constructor
  · exact fun h => ⟨fun x y => by_contra fun hxy => h.false ⟨(x, y), hxy⟩⟩
  · exact fun h => ⟨fun z => z.2 (Subsingleton.elim _ _)⟩

end TopComb.HW
