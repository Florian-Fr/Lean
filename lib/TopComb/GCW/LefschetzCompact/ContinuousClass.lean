module

public import TopComb.GCW.LefschetzCompact.RepresentationClass
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous
public import TauCeti.RepresentationTheory.RepresentationRing.Restriction
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup

@[expose] public section

/-!
# Representations that factor through a finite quotient, in the ring of continuous representations

Let `G` be a topological group, `k` a topological field and `R(G)` the representation ring of the
continuous finite-dimensional representations of `G` over `k`.

* `contRepRingRes φ`: restriction `R(H) → R(G)` along a continuous homomorphism `φ : G → H`;
* `contClassOfRep ρ`: the class in `R(G)` of a continuous finite-dimensional representation `ρ` on
  a vector space of any universe;
* `contRepEulerClass ρ = ∑ᵢ (-1)ⁱ [ρᵢ]` for a sequence of representations;
* `inflation N : R(G/N; k) → R(G)` for an open normal subgroup `N`, where all representations of the
  discrete group `G/N` are admitted, and `inflation_repEulerClass`.
-/

noncomputable section

open CategoryTheory TauCeti MonoidalCategory

universe u v v' w

namespace TopComb

variable {k : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k]

section Restriction

variable {G : Type v} {H : Type v'} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

omit [IsTopologicalRing k] in
/-- Restriction along a continuous homomorphism preserves continuity of representations. -/
theorem isContinuous_res (φ : G →* H) (hφ : Continuous φ) (V : ContFDRep k H) :
    FDRep.isContinuous k G ((Action.res (FGModuleCat.{u} k) φ).obj V.obj) :=
  FDRep.isContinuous_iff.2 fun f v => (FDRep.isContinuous_iff.1 V.property f v).comp hφ

/-- The restriction functor on continuous representations. -/
def contRes (φ : G →* H) (hφ : Continuous φ) : ContFDRep k H ⥤ ContFDRep k G :=
  (FDRep.isContinuous k G).lift ((FDRep.isContinuous k H).ι ⋙ Action.res (FGModuleCat.{u} k) φ)
    (isContinuous_res φ hφ)

instance (φ : G →* H) (hφ : Continuous φ) : (contRes (k := k) φ hφ).Additive where
  map_add := rfl

/-- **Restriction of continuous representations** along a continuous homomorphism `φ : G → H`, as a
ring homomorphism `R(H) → R(G)`. -/
def contRepRingRes (φ : G →* H) (hφ : Continuous φ) : contRepRing k H →+* contRepRing k G where
  toFun := SplitK0.map (contRes φ hφ)
  __ := SplitK0.map (contRes φ hφ)
  map_one' := by
    rw [SplitK0.one_def, SplitK0.map_of, SplitK0.one_def]
    exact SplitK0.of_congr ((FDRep.isContinuous k G).isoMk
      (Functor.Monoidal.εIso (Action.res (FGModuleCat.{u} k) φ)).symm)
  map_mul' := by
    rw [AddMonoidHom.map_mul_iff]
    refine SplitK0.hom_ext fun X => SplitK0.hom_ext fun Y => ?_
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply, AddMonoidHom.compl₂_apply,
      AddMonoidHom.comp_apply, SplitK0.of_mul_of, SplitK0.map_of]
    exact SplitK0.of_congr ((FDRep.isContinuous k G).isoMk
      (Functor.Monoidal.μIso (Action.res (FGModuleCat.{u} k) φ) X.obj Y.obj).symm)

/-- Restriction of the class of a representation. -/
theorem contRepRingRes_of (φ : G →* H) (hφ : Continuous φ) (V : ContFDRep k H) :
    contRepRingRes φ hφ (SplitK0.of V) = SplitK0.of ((contRes φ hφ).obj V) :=
  SplitK0.map_of _ V

/-- Restriction commutes with forgetting continuity. -/
theorem contRepRingToRepRing_res (φ : G →* H) (hφ : Continuous φ) (x : contRepRing k H) :
    contRepRingToRepRing k G (contRepRingRes φ hφ x) =
      repRingRes k φ (contRepRingToRepRing k H x) := by
  refine DFunLike.congr_fun (f := ((contRepRingToRepRing k G).comp
    (contRepRingRes φ hφ)).toAddMonoidHom) (g := ((repRingRes k φ).comp
      (contRepRingToRepRing k H)).toAddMonoidHom) (SplitK0.hom_ext fun V => ?_) x
  change contRepRingToRepRing k G (contRepRingRes φ hφ (SplitK0.of V)) =
    repRingRes k φ (contRepRingToRepRing k H (SplitK0.of V))
  rw [contRepRingRes_of, contRepRingToRepRing_of, contRepRingToRepRing_of, repRingRes_of]
  rfl

end Restriction

section Class

variable {G : Type v} [Group G] [TopologicalSpace G]

open scoped Classical in
/-- **The class of a continuous finite-dimensional representation** `ρ` in the ring `R(G)` of
continuous representations, computed in coordinates; it is `0` if `ρ` is not finite-dimensional or
not continuous. -/
def contClassOfRep {V : Type w} [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    contRepRing k G :=
  if h : ∃ _ : Module.Finite k V, FDRep.isContinuous k G (FDRep.of (coordinateRep ρ)) then
    SplitK0.of ⟨FDRep.of (@coordinateRep _ _ _ _ _ _ _ h.choose ρ), h.choose_spec⟩
  else 0

/-- The class of a graded representation `ρ₀, ρ₁, …`: `∑ᵢ (-1)ⁱ [ρᵢ] ∈ R(G)`. -/
def contRepEulerClass {V : ℕ → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) : contRepRing k G :=
  ∑ᶠ i, (-1 : ℤ) ^ i • contClassOfRep (ρ i)

end Class

section Inflation

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal] (hN : IsOpen (N : Set G))

/-- **Inflation** `R(G/N; k) → R(G)` for an open normal subgroup `N` of `G`: every representation of
the discrete group `G/N` is a continuous representation of `G`. -/
def inflation : repRing k (G ⧸ N) →+* contRepRing k G :=
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  (contRepRingRes (QuotientGroup.mk' N) QuotientGroup.continuous_mk).comp
    (contRepRingEquivRepRing k (G ⧸ N)).symm.toRingHom

/-- Forgetting continuity, inflation is restriction along `G → G/N`. -/
theorem contRepRingToRepRing_inflation (x : repRing k (G ⧸ N)) :
    contRepRingToRepRing k G (inflation N hN x) = repRingRes k (QuotientGroup.mk' N) x := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  refine (contRepRingToRepRing_res _ _ _).trans (congrArg _ ?_)
  exact (contRepRingEquivRepRing_apply k (G ⧸ N) _).symm.trans
    ((contRepRingEquivRepRing k (G ⧸ N)).apply_symm_apply x)

/-- Inflation of the class of a representation `ρ` of `G/N` is the class of the representation
`g ↦ ρ(gN)` of `G`. -/
theorem inflation_classOfRep {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k (G ⧸ N) V) :
    inflation N hN (classOfRep ρ) = contClassOfRep (ρ.comp (QuotientGroup.mk' N)) := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  by_cases hV : Module.Finite k V
  · have hc : FDRep.isContinuous k G (FDRep.of (coordinateRep (ρ.comp (QuotientGroup.mk' N)))) :=
      FDRep.isContinuous_iff.2 fun f v => (continuous_of_discreteTopology (f := fun q : G ⧸ N =>
        f (coordinateRep ρ q v))).comp QuotientGroup.continuous_mk
    rw [classOfRep, dite_eq_left hV, contClassOfRep, dite_eq_left ⟨hV, hc⟩]
    refine (congrArg (contRepRingRes _ _) (contRepRingEquivRepRing_symm_of _ _ _)).trans ?_
    exact contRepRingRes_of _ _ _
  · rw [classOfRep, dite_eq_right hV, map_zero, contClassOfRep, dite_eq_right fun h => hV h.choose]

/-- Inflation of the class of a graded representation. -/
theorem inflation_repEulerClass [Finite (G ⧸ N)] [CharZero k] {V : ℕ → Type w}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k (G ⧸ N) (V i))
    (h : Cech.GradedFG k V) :
    inflation N hN (repEulerClass ρ) =
      contRepEulerClass fun i => (ρ i).comp (QuotientGroup.mk' N) := by
  obtain ⟨-, n, hn⟩ := h
  have hsupp : (Function.support fun i => (-1 : ℤ) ^ i • classOfRep (ρ i)).Finite := by
    refine (Set.finite_Iic n).subset fun i hi => ?_
    by_contra hi'
    have := hn i (not_le.1 hi')
    refine hi ?_
    change (-1 : ℤ) ^ i • classOfRep (ρ i) = 0
    rw [classOfRep_eq_zero, smul_zero]
  refine ((inflation N hN).toAddMonoidHom.map_finsum hsupp).trans (finsum_congr fun i => ?_)
  exact (map_zsmul (inflation N hN) _ _).trans (congrArg _ (inflation_classOfRep N hN (ρ i)))

end Inflation

end TopComb
