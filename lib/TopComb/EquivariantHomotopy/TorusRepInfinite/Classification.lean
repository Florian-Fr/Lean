module

public import TopComb.EquivariantHomotopy.TorusRep.RealRepresentationRing
public import TopComb.EquivariantHomotopy.TorusRepInfinite.GeneralizedSpheres

/-! # Dimension classification and the composite from the real representation ring -/

@[expose] public section

open TauCeti

namespace TopComb.TorusRep

open HomotopySphere HomotopyRep GHType

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]

/-- Equality of the dimension functions on the space of closed subgroups detects
equivariant homotopy equivalence. Dimensions use zero for the empty fixed sphere. -/
theorem equivalent_iff_dimensions {X Y : Type} [TopologicalSpace X] [MulAction T X]
    [TopologicalSpace Y] [MulAction T Y] {d d' : Subgroup T → ℕ} {k : ℕ}
    (e : T ≃ₜ* (Fin k → Circle)) (hX : Geometric X d) (hY : Geometric Y d') :
    GHomotopyEquivalent T X Y ↔
      (fun H : SubgroupSpace T => d H.toSubgroup) = fun H : SubgroupSpace T => d' H.toSubgroup := by
  constructor
  · exact fun h => funext fun H => hX.spheres.unique (h.hasDimensions hY.spheres) _ H.isClosed
  · exact fun h => gHomotopyEquivalent_of_dimensions e hX hY fun H hH =>
      congrFun h ⟨H, hH⟩

variable [ConnectedSpace T] (hT : TopologicalGroup.IsFiniteDimRealLieGroup T)

/-- The successive changes of category identify generalized homotopy representation
classes in the Grothendieck group with virtual real representations. -/
noncomputable def generalizedSphereEquiv :
    contRepRing ℝ T ≃+ RepGroup (generalizedRepTypes T) :=
  ((AddEquiv.ofBijective _ (finiteSphereHom_bijective hT)).trans
    (AddEquiv.ofBijective _ (map_finiteRepTypes_bijective hT))).trans
      (AddEquiv.ofBijective _ (map_repTypes_bijective hT))

/-- Every generalized class has a unique virtual linear lift along the three maps. -/
theorem existsUnique_linear_lift (y : RepGroup (generalizedRepTypes T)) :
    ∃! x : contRepRing ℝ T,
      RepGroup.map (repTypes_le T)
        (RepGroup.map (finiteRepTypes_le T) (finiteSphereHom hT x)) = y :=
  ⟨(generalizedSphereEquiv hT).symm y, (generalizedSphereEquiv hT).apply_symm_apply y,
    fun _ h => (generalizedSphereEquiv hT).injective
      (h.trans ((generalizedSphereEquiv hT).apply_symm_apply y).symm)⟩

end TopComb.TorusRep
