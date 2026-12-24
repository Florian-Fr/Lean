module

public import TopComb.EquivariantHomotopy.FixedHomotopy
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence
public import TopComb.EquivariantHomotopy.TorusRepInfinite.JoinLifting

/-!
# The equivariant theorem of J. H. C. Whitehead for spaces with the lifting property

Let `A` and `B` be `T`-spaces with the lifting property of
`TopComb.EquivariantHomotopy.TorusRepInfinite.LiftingSpaces`. A `T`-map `f : A → B` such that `f^H`
is a weak homotopy equivalence for every closed subgroup `H` is a `T`-homotopy equivalence
(`TopComb.TorusRep.HasLifting.gHomotopyEquivalent`). For `T`-complexes this is T. tom Dieck,
*Transformation Groups*, II (2.7).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

universe u

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {A B : Type u} [TopologicalSpace A]
  [TopologicalSpace B] [MulAction T A] [MulAction T B]

/-- The mapping path space of `f : A → B`: the pairs of a point `a` and a path which starts at
`f(a)`. -/
def MapPath (f : GMap T A B) : Type u := {p : A × C(I, B) // p.2 0 = f.1 p.1}

instance (f : GMap T A B) : TopologicalSpace (MapPath f) :=
  inferInstanceAs (TopologicalSpace {p : A × C(I, B) // p.2 0 = f.1 p.1})

variable [ContinuousSMul T A] [ContinuousSMul T B]

instance (f : GMap T A B) : MulAction T (MapPath f) where
  smul g p := ⟨(g • p.1.1, ⟨fun t => g • p.1.2 t, p.1.2.continuous.const_smul g⟩),
    (congrArg (g • ·) p.2).trans (f.2 g _).symm⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul T _) (ContinuousMap.ext fun _ => one_smul T _))
  mul_smul g g' _ := Subtype.ext (Prod.ext (mul_smul g g' _)
    (ContinuousMap.ext fun _ => mul_smul g g' _))

instance (f : GMap T A B) : ContinuousSMul T (MapPath f) := by
  refine ⟨Continuous.subtype_mk (Continuous.prodMk ?_
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _⟩
  · exact continuous_fst.smul (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  · change Continuous fun p : (T × MapPath f) × I => p.1.1 • p.1.2.1.2 p.2
    have h : Continuous fun p : (T × MapPath f) × I => p.1.2.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    exact (continuous_fst.comp continuous_fst).smul (h.eval continuous_snd)

/-- The end point of the path. -/
def MapPath.endpoint (f : GMap T A B) : GMap T (MapPath f) B :=
  ⟨⟨fun p => p.1.2 1, (continuous_snd.comp continuous_subtype_val).eval continuous_const⟩,
    fun _ _ => rfl⟩

/-- The projection to the source. -/
def MapPath.source (f : GMap T A B) : GMap T (MapPath f) A :=
  ⟨⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩, fun _ _ => rfl⟩

omit [ContinuousSMul T A] in
/-- If `f` has the disk lifting property on all fixed sets, then the end point map of the mapping
path space is acyclic. -/
theorem MapPath.isAcyclic_endpoint (f : GMap T A B)
    (hf : ∀ H : Subgroup T, IsClosed (H : Set T) → ∀ n, HasDiskLifting (fixedSetMap f.1 f.2 H) n) :
    IsAcyclicMap (T := T) (endpoint f).1 := by
  have key (H : Subgroup T) (hH : IsClosed (H : Set T)) (n : ℕ) (v : C(CubeDisk n, B))
      (hv : ∀ h ∈ H, ∀ x, h • v x = v x) (φ : CubeDisk.boundary n → MapPath f) (hφ : Continuous φ)
      (hφH : ∀ h ∈ H, ∀ x, h • φ x = φ x) (hφv : ∀ x, (endpoint f).1 (φ x) = v x.1) :
      ∃ F : C(CubeDisk n, MapPath f), (∀ h ∈ H, ∀ x, h • F x = F x) ∧
        (∀ x : CubeDisk.boundary n, F x.1 = φ x) ∧ ∀ x, (endpoint f).1 (F x) = v x := by
    have hφ₁ : Continuous fun x => (φ x).1.1 := continuous_fst.comp (continuous_subtype_val.comp hφ)
    have hφ₂ : Continuous fun x => (φ x).1.2 := continuous_snd.comp (continuous_subtype_val.comp hφ)
    have hs : Continuous fun p : I × CubeDisk.boundary n => (φ p.2).1.2 (σ p.1) :=
      (hφ₂.comp continuous_snd).eval (unitInterval.continuous_symm.comp continuous_fst)
    obtain ⟨H', K', hH₀, hHs, hK, hKH⟩ := (hf H hH n).exists_lift
      ⟨fun x => ⟨v x, fun g => hv g g.2 x⟩, v.continuous.subtype_mk _⟩
      ⟨fun p => ⟨(φ p.2).1.2 (σ p.1), fun g => congrArg (fun q : MapPath f => q.1.2 (σ p.1))
        (hφH g g.2 p.2)⟩, hs.subtype_mk _⟩ (fun x => Subtype.ext (by
          change (φ x).1.2 (σ 0) = v x.1
          rw [unitInterval.symm_zero]
          exact hφv x))
      ⟨fun x => ⟨(φ x).1.1, fun g => congrArg (fun q : MapPath f => q.1.1) (hφH g g.2 x)⟩,
        hφ₁.subtype_mk _⟩ fun x => Subtype.ext (by
          change f.1 (φ x).1.1 = (φ x).1.2 (σ 1)
          rw [unitInterval.symm_one, (φ x).2])
    have hc : Continuous fun p : CubeDisk n × I => (H' (σ p.2, p.1) : B) :=
      continuous_subtype_val.comp (H'.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst))
    refine ⟨⟨fun x => ⟨((K' x).1, ⟨fun t => (H' (σ t, x)).1,
      hc.comp (by fun_prop : Continuous fun t : I => (x, t))⟩), ?_⟩, ?_⟩,
      fun g hg x => ?_, fun x => ?_, fun x => ?_⟩
    · change (H' (σ 0, x)).1 = f.1 (K' x).1
      rw [unitInterval.symm_zero, ← hKH]
      rfl
    · exact Continuous.subtype_mk ((continuous_subtype_val.comp K'.continuous).prodMk
        (ContinuousMap.continuous_of_continuous_uncurry _ hc)) _
    · exact Subtype.ext (Prod.ext ((K' x).2 ⟨g, hg⟩)
        (ContinuousMap.ext fun t => (H' (σ t, x)).2 ⟨g, hg⟩))
    · refine Subtype.ext (Prod.ext (congrArg Subtype.val (hK x)) (ContinuousMap.ext fun t => ?_))
      refine (congrArg Subtype.val (hHs (σ t) x)).trans ?_
      change (φ x).1.2 (σ (σ t)) = _
      rw [unitInterval.symm_symm]
    · change (H' (σ 1, x)).1 = v x
      rw [unitInterval.symm_one, hH₀]
      rfl
  constructor
  · intro H hH y hy
    have h0 (x : CubeDisk.boundary 0) : False := by
      have := x.2
      simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at this
    obtain ⟨F, hF, -, hFv⟩ := key H hH 0 (ContinuousMap.const _ y) (fun h hh _ => hy ⟨h, hh⟩)
      (fun x => (h0 x).elim) (continuous_iff_continuousAt.mpr fun x => (h0 x).elim)
      (fun _ _ x => (h0 x).elim) fun x => (h0 x).elim
    exact ⟨F (CubeDisk.center 0), fun g => hF g g.2 _, hFv _⟩
  · intro H hH n v φ hv hφ hφH hφv
    obtain ⟨F, hF, hFf, hFv⟩ := key H hH n v (fun h hh x => (hv h hh x).symm) (fun x => φ x.1)
      (continuousOn_iff_continuous_domRestrict.mp hφ) (fun h hh x => (hφH h hh x.1 x.2).symm)
      fun x => hφv x.1 x.2
    exact ⟨F, fun h hh x => (hF h hh x).symm, fun x hx => hFf ⟨x, hx⟩, hFv⟩

/-- A `T`-map which is a weak homotopy equivalence on all fixed sets has a right inverse up to
`T`-homotopy if its target has the lifting property. -/
theorem HasLifting.exists_right_inverse (hB : HasLifting T B) (f : GMap T A B)
    (hf : ∀ H : Subgroup T, IsClosed (H : Set T) →
      (fixedSetMap f.1 f.2 H).IsWeakHomotopyEquivalence) :
    ∃ g : GMap T B A, IsGHomotopic T (f.1.comp g.1) (ContinuousMap.id B) := by
  obtain ⟨F, hF⟩ := hB _ _ (MapPath.endpoint f) (MapPath.isAcyclic_endpoint f fun H hH n =>
    ((hf H hH).isNConnected n).hasDiskLifting le_rfl) GMap.id
  refine ⟨(MapPath.source f).comp F, IsGHomotopic.trans ?_ hF.symm⟩
  refine ⟨⟨fun p => (F.1 p.2).1.2 p.1, ((continuous_snd.comp (continuous_subtype_val.comp
    (F.1.continuous.comp continuous_snd)))).eval continuous_fst⟩, fun g t x => ?_, fun x => ?_,
    fun _ => rfl⟩
  · exact congrArg (fun q : MapPath f => q.1.2 t) (F.2 g x)
  · exact (F.1 x).2

/-- **The equivariant Whitehead theorem** for spaces with the lifting property: a `T`-map which is a
weak homotopy equivalence on the fixed sets of all closed subgroups is a `T`-homotopy
equivalence. -/
theorem HasLifting.exists_inverse (hA : HasLifting T A) (hB : HasLifting T B)
    (f : GMap T A B) (hf : ∀ H : Subgroup T, IsClosed (H : Set T) →
      (fixedSetMap f.1 f.2 H).IsWeakHomotopyEquivalence) :
    ∃ g : GMap T B A, IsGHomotopic T (g.1.comp f.1) (ContinuousMap.id A) ∧
      IsGHomotopic T (f.1.comp g.1) (ContinuousMap.id B) := by
  obtain ⟨g, hg⟩ := hB.exists_right_inverse f hf
  obtain ⟨k, hk⟩ := hA.exists_right_inverse g fun H hH =>
    (hf H hH).of_postcomp (ContinuousMap.IsWeakHomotopyEquivalence.id.of_homotopic
      (hg.symm.fixed (f := GMap.id) (f' := f.comp g) H))
  -- `f ≃ f g k ≃ k`
  have h : IsGHomotopic T k.1 f.1 := (hg.comp_right k).symm.trans (hk.comp_left f)
  exact ⟨g, (h.symm.comp_left g).trans hk, hg⟩

/-- The two spaces in the equivariant Whitehead theorem are `T`-homotopy equivalent. -/
theorem HasLifting.gHomotopyEquivalent (hA : HasLifting T A) (hB : HasLifting T B)
    (f : GMap T A B) (hf : ∀ H : Subgroup T, IsClosed (H : Set T) →
      (fixedSetMap f.1 f.2 H).IsWeakHomotopyEquivalence) : GHomotopyEquivalent T A B :=
  ⟨f, hA.exists_inverse hB f hf⟩

end TopComb.TorusRep
