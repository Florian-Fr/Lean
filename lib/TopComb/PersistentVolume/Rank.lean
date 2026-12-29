module

public import TopComb.PersistentVolume.Barcode
public import TopComb.PersistentVolume.Volume

/-!
# Ranks from the volume representatives

The intervals containing both endpoints compute the rank of the map
in homology, including for the basis of volume optimal cycles.
-/

@[expose] public section

open Module Set TauCeti TopComb.PersistenceModules

namespace TopComb.PersistentVolume.Filtration

variable {V P : Type*} [LinearOrder V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  [Finite V] (X : Filtration K P) (F : Type*) [Field F] (q : ℕ)

/-- The rank of the homology map counts the birth simplices already present
at `s` whose paired death, if any, comes strictly after `t`. -/
theorem rank_transition {s t : P} (h : s ≤ t) :
    finrank F (LinearMap.range (structureMap (X.diagram F q) h)) =
      {b : X.Birth F q | X.time b.val ≤ s ∧
        ∀ d, X.Paired F b.val d → t < X.time d}.ncard := by
  obtain ⟨_,hx,_⟩ := X.exists_optimalPersistenceBasis F q
  obtain ⟨D,_⟩ := hx.exists_decomposition
  let := Fintype.ofFinite V
  have := D.isPointwiseFinite (fun _ => Set.toFinite _)
  rw [D.finrank_range_structureMap h]
  congr 1
  ext b
  exact ⟨fun h' => ⟨h'.1.1,h'.2.2⟩,
    fun h' => ⟨⟨h'.1,fun d hd => h.trans_lt (h'.2 d hd)⟩,h'.1.trans h,h'.2⟩⟩

end TopComb.PersistentVolume.Filtration
