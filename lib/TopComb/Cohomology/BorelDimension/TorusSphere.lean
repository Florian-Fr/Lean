module

public import TopComb.Cohomology.BorelDimension.ConeDimension
public import TopComb.Cohomology.BorelDimension.FixedSphere
public import TopComb.Cohomology.BorelDimension.TorusEuler
public import TopComb.Cohomology.BorelDimension.TorusWeights
public import TopComb.GCW.BorelFixedCells

/-!
# Fixed point sets of tori on rational cohomology spheres

Let `T = (S¹)ⁿ` act on a complex `X` of bounded dimension with finitely many isotropy groups. For
the inclusion of the fixed point set of a closed subgroup we determine products of classes of
characters that annihilate the kernel and the cokernel on Borel cohomology. If `X` is a cohomology
sphere over a field `K` of characteristic zero, the cone pair of `X` has a free module of rank one
as cohomology, and the localization shows that the fixed point set of the torus, or of a subtorus,
is again a cohomology sphere or empty.

* `TopComb.TorusEuler.exists_vanishing`: products of classes that vanish off an invariant subset;
* `TopComb.TorusEuler.exists_annihilates_fixed`, `TopComb.TorusEuler.exists_annihilates_top`: the
  annihilators for `X^H ⊆ X` and `X^T ⊆ X^H`;
* `TopComb.TorusEuler.isShiftedSphere_of_trivial`: the argument with the rank;
* `TopComb.TorusEuler.exists_isShiftedSphere_fixed`: the theorem on fixed points.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set TopCat Topology TauCeti MulAction DirectSum
open scoped TensorProduct

namespace TopComb.TorusEuler

open BorelDimension TorusBorel TorusWeights ElementaryLocalization

variable {n : ℕ} {X : Type} [TopologicalSpace X] [MulAction (Fin n → Circle) X]
  [ContinuousSMul (Fin n → Circle) X]

local notation "T" => Fin n → Circle

/-! ### Products of classes that vanish -/

/-- Let `X` be a relative `T`-complex over `A` of bounded dimension with finitely many isotropy
groups, and let `Y` be a `T`-space with a map to `X` that is equivariant along a homomorphism
`φ : T → T`. Suppose that for every isotropy group `S` of `X ∖ A` that contains the isotropy group
of the image of a point of `Y` there is a character `χ` that is trivial on `S` such that `χ ∘ φ` has
the property `P`. Then a product of classes of characters with the property `P` vanishes on the
Borel construction of the part of `Y` over `X ∖ A`. -/
theorem exists_vanishing (K : Type) [CommRing K] {A : SubMulAction T X}
    (L : RelGCWComplex T univ (A : Set X)) {d : ℕ} (hd : L.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : L.cell n, L.isotropy n j = H}.Finite)
    {Y : Type} [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y] (φ : T →ₜ* T) (j : C(Y, X))
    (hj : ∀ g y, j (g • y) = φ g • j y) {E : SubMulAction T Y} (hE : ∀ y, y ∈ E ↔ j y ∈ A)
    {P : (T →ₜ* Circle) → Prop} (h : ∀ x ∉ A, IsClosed (stabilizer T x : Set T) →
      (∃ y, stabilizer T (j y) ≤ stabilizer T x) →
        ∃ χ : T →ₜ* Circle, P (χ.comp φ) ∧ ∀ g ∈ stabilizer T x, χ g = 1) :
    ∃ (m : ℕ) (s : CohomologyGroup K (of (MilnorJoin.Base T)) m), cohomologyOf m s ∈ classes K P ∧
      JoinBorel.basePull K (subMulActionCompl E) m s = 0 := by
  classical
  obtain ⟨r, U, H, ho, hcov, hH, hf⟩ := JoinBorel.exists_orbitCover L hd hfin
  let c : C(subMulActionCompl E, subMulActionCompl A) :=
    ⟨fun y ↦ ⟨j y.1, fun h ↦ y.2 ((hE _).2 h)⟩, by fun_prop⟩
  have hc (g : T) (y : subMulActionCompl E) : c (g • y) = φ g • c y := Subtype.ext (hj g y.1)
  let V (i : Fin r) : SubMulAction T (subMulActionCompl E) :=
    { carrier := c ⁻¹' (U i : Set (subMulActionCompl A))
      smul_mem' := fun g y hy ↦ by
        change c (g • y) ∈ U i
        rw [hc]
        exact (U i).smul_mem _ hy }
  let ι := {i : Fin r // Nonempty (V i)}
  let e := (Fintype.equivFin ι).symm
  have key (i : ι) : ∃ χ : T →ₜ* Circle, P χ ∧ ∃ f : C(V i.1, Circle),
      ∀ (g : T) y, f (g • y) = χ g * f y := by
    obtain ⟨i, ⟨y⟩⟩ := i
    obtain ⟨m, q, hq⟩ := hH i
    obtain ⟨x, hx, hs⟩ := JoinBorel.exists_stabilizer_eq_isotropy L m q
    let F := (hf i).some
    have h1 : stabilizer T (j y.1.1) ≤ stabilizer T x := fun g hg ↦ by
      rw [hs, hq]
      have h2 : g • (⟨c y.1, y.2⟩ : U i) = ⟨c y.1, y.2⟩ := Subtype.ext (Subtype.ext hg)
      have h3 : g • F ⟨c y.1, y.2⟩ = F ⟨c y.1, y.2⟩ := by rw [← F.map_smul, h2]
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (F ⟨c y.1, y.2⟩)
      rw [← ha] at h3
      have h4 := QuotientGroup.eq.1 (show ((g * a : T) : T ⧸ H i) = (a : T ⧸ H i) from h3)
      rwa [mul_inv_rev, mul_comm a⁻¹, inv_mul_cancel_right, inv_mem_iff] at h4
    obtain ⟨χ, hχ, hk⟩ := h x hx
      (by rw [hs]; exact (L.cells m).isClosed_isotropy q) ⟨_, h1⟩
    rw [hs, hq] at hk
    let p : C(T ⧸ H i, Circle) := ⟨Quotient.lift (fun g : T ↦ χ g) fun a b h ↦ by
      have := hk _ (QuotientGroup.leftRel_apply.1 h)
      rwa [map_mul, map_inv, inv_mul_eq_one] at this, χ.continuous_toFun.quotient_lift _⟩
    have hp (g : T) (z : T ⧸ H i) : p (g • z) = χ g * p z :=
      Quotient.inductionOn z fun z ↦ map_mul χ g z
    refine ⟨χ.comp φ, hχ, ⟨fun y ↦ p (F ⟨c y.1, y.2⟩), p.continuous.comp (F.continuous.comp
      ((c.continuous.comp continuous_subtype_val).subtype_mk _))⟩, fun g y ↦ ?_⟩
    have h2 : (⟨c (g • y).1, (g • y).2⟩ : U i) = φ g • ⟨c y.1, y.2⟩ := Subtype.ext (hc g y.1)
    change p (F ⟨c (g • y).1, (g • y).2⟩) = _
    rw [h2, F.map_smul, hp]
    rfl
  choose χ hχ f hf' using key
  refine ⟨_, _, cupProd_mem_classes (fun a ↦ χ (e a)) fun a ↦ hχ _,
    JoinBorel.cupProd_eq_zero_of_cover (fun a ↦ V (e a).1) (fun a ↦ (ho _).preimage c.continuous)
      (fun y ↦ ?_) _ fun a ↦ JoinBorel.basePull_characterChern_eq_zero K _ (f (e a)) (hf' (e a))⟩
  obtain ⟨i, hi⟩ := hcov (c y)
  refine ⟨e.symm ⟨i, ⟨⟨y, hi⟩⟩⟩, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hi

variable {K : Type} [Field K]

/-- If a class vanishes on the Borel construction of `X ∖ A`, `A` closed and taut, then it
annihilates the kernel and the cokernel of the restriction to `A`. -/
theorem annihilates_of_basePull_eq_zero {A : SubMulAction T X} (h : IsGCofibration T (A : Set X))
    {d : ℕ} {s : CohomologyGroup K (of (MilnorJoin.Base T)) d}
    (hs : JoinBorel.basePull K (subMulActionCompl A) d s = 0) :
    Annihilates (cohomologyOf d s) (Volovikov.subMulActionIncl A) := by
  classical
  have h1 := JoinBorel.localization_of_eq_zero h.1 (JoinBorel.isTaut_of_cofibration K A h) hs
  refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [baseAlgebra_smul_def, baseMap, cohomologyRingMap_of, ← DirectSum.sum_support_of x,
      Finset.mul_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have h₁ : JoinBorel.pull K (Volovikov.subMulActionIncl A) m (x m) = 0 :=
      (cohomologyRingMap_apply _ x m).symm.trans (DFunLike.congr_fun hx m)
    refine (cohomologyOf_mul rfl (JoinBorel.basePull K X d s) (x m)).trans ?_
    rw [(h1 m).1 _ h₁, map_zero]
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [map_zero, smul_zero]⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, ha, hb, smul_add]⟩
    | of m y =>
      obtain ⟨x, hx⟩ := (h1 m).2 y
      refine ⟨cohomologyOf _ x, (cohomologyRingMap_of _ _ _).trans ?_⟩
      refine (congrArg _ hx).trans ?_
      rw [baseAlgebra_smul_def, baseMap, cohomologyRingMap_of]
      exact (cohomologyOf_mul rfl _ _).symm

/-! ### Fixed point sets -/

section Complex

/-- A `T`-complex as a relative complex over the fixed point set of a subgroup. -/
def relFixed (L : GCWComplex T (univ : Set X)) (H : Subgroup T) :
    RelGCWComplex T univ (fixed H X : Set X) :=
  RelGCWComplex.IsSubcomplex.rel (K := L) (fixed_subcomplex L H)

theorem relFixed_skeletonLT (L : GCWComplex T (univ : Set X)) {d : ℕ} (hd : L.skeletonLT d = univ)
    (H : Subgroup T) : (relFixed L H).skeletonLT d = univ := by
  change (fixed H X : Set X) ∪ L.skeletonLT d = univ
  rw [hd, union_univ]

theorem relFixed_finite (L : GCWComplex T (univ : Set X))
    (hfin : (range (stabilizer T : X → Subgroup T)).Finite) (H : Subgroup T) :
    {J | ∃ m, ∃ j : (relFixed L H).cell m, (relFixed L H).isotropy m j = J}.Finite := by
  refine hfin.subset ?_
  rintro J ⟨n, j, rfl⟩
  obtain ⟨x, -, hx⟩ := JoinBorel.exists_stabilizer_eq_isotropy (relFixed L H) n j
  exact ⟨x, hx⟩

/-- **The annihilator for `X^H ⊆ X`**: a product of classes of characters that are nontrivial on
`H`. -/
theorem exists_annihilates_fixed (L : GCWComplex T (univ : Set X)) {d : ℕ}
    (hd : L.skeletonLT d = univ) (hfin : (range (stabilizer T : X → Subgroup T)).Finite)
    (H : Subgroup T) :
    ∃ s ∈ classes K fun χ : T →ₜ* Circle ↦ ∃ h ∈ H, χ h ≠ 1,
      Annihilates s (Volovikov.subMulActionIncl (fixed H X)) := by
  obtain ⟨m, s, hs, h0⟩ := exists_vanishing K (relFixed L H) (relFixed_skeletonLT L hd H)
    (relFixed_finite L hfin H) (Y := X) (ContinuousMonoidHom.id T) (ContinuousMap.id X)
    (fun _ _ ↦ rfl) (E := fixed H X) (fun _ ↦ Iff.rfl)
    (P := fun χ ↦ ∃ h ∈ H, χ h ≠ 1) (fun x hx hc _ ↦ by
      rw [mem_fixed] at hx
      obtain ⟨g, hg, hx⟩ := IsConcreteLE.not_le_iff_exists.1 hx
      obtain ⟨χ, h1, h2⟩ := exists_character_ne_one hc hx
      exact ⟨χ, ⟨g, hg, h1⟩, h2⟩)
  exact ⟨_, hs, annihilates_of_basePull_eq_zero (relFixed L H).isGCofibration h0⟩

/-- **The annihilator for `X^T ⊆ X^H`**: a product of classes of nontrivial characters that are
trivial on `H`. -/
theorem exists_annihilates_top (L : GCWComplex T (univ : Set X)) {d : ℕ}
    (hd : L.skeletonLT d = univ) (hfin : (range (stabilizer T : X → Subgroup T)).Finite)
    (H : Subgroup T) :
    ∃ s ∈ classes K fun χ : T →ₜ* Circle ↦ χ ≠ 1 ∧ ∀ h ∈ H, χ h = 1,
      Annihilates s (Volovikov.subMulActionIncl (fixed (⊤ : Subgroup T) (fixed H X))) := by
  have hE (y : fixed H X) : y ∈ fixed (⊤ : Subgroup T) (fixed H X) ↔
      y.1 ∈ fixed (⊤ : Subgroup T) X :=
    ⟨fun h g ↦ congrArg Subtype.val (h g), fun h g ↦ Subtype.ext (h g)⟩
  obtain ⟨m, s, hs, h0⟩ := exists_vanishing K (relFixed L ⊤) (relFixed_skeletonLT L hd ⊤)
    (relFixed_finite L hfin ⊤) (Y := fixed H X) (ContinuousMonoidHom.id T)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ ↦ rfl)
      (E := fixed (⊤ : Subgroup T) (fixed H X)) hE
    (P := fun χ ↦ χ ≠ 1 ∧ ∀ h ∈ H, χ h = 1) (fun x hx hc ⟨y, hy⟩ ↦ by
      rw [mem_fixed, top_le_iff] at hx
      obtain ⟨χ, h1, h2⟩ := exists_character_trivial_on hc hx
      exact ⟨χ, ⟨h1, fun h hh ↦ h2 h (hy (((mem_fixed H y.1).1 y.2) hh))⟩, h2⟩)
  refine ⟨_, hs, annihilates_of_basePull_eq_zero ?_ h0⟩
  exact isGCofibration_restrict (relFixed L ⊤).isGCofibration (fixed H X : Set X)
    (fun f hf x hx g ↦ (hf g.1 x).symm.trans (congrArg f (hx g))) (id : T → T) (fun _ _ ↦ rfl) hE

/-! ### Restriction along a homomorphism -/

/-- The `T`-space `X` with the action restricted along a homomorphism `φ : T → T`. -/
def Along {n : ℕ} (_ : (Fin n → Circle) →ₜ* (Fin n → Circle)) (X : Type) : Type := X

instance alongTopology (φ : T →ₜ* T) : TopologicalSpace (Along φ X) :=
  inferInstanceAs (TopologicalSpace X)

instance alongAction (φ : T →ₜ* T) : MulAction T (Along φ X) := MulAction.compHom X φ.toMonoidHom

instance alongContinuous (φ : T →ₜ* T) : ContinuousSMul T (Along φ X) :=
  ⟨(continuous_smul (M := T) (X := X)).comp
    ((φ.continuous_toFun.comp continuous_fst).prodMk continuous_snd)⟩

/-- The annihilator for the fixed point set of the image of `φ : T → T`, for the action along `φ`.
-/
theorem exists_annihilates_along (L : GCWComplex T (univ : Set X)) {d : ℕ}
    (hd : L.skeletonLT d = univ) (hfin : (range (stabilizer T : X → Subgroup T)).Finite)
    (φ : T →ₜ* T) :
    ∃ s ∈ classes K fun χ : T →ₜ* Circle ↦ χ ≠ 1,
      Annihilates s (Volovikov.subMulActionIncl (fixed (⊤ : Subgroup T) (Along φ X))) := by
  let j : C(Along φ X, X) := ⟨fun x ↦ (show X from x), continuous_id⟩
  have hE (y : Along φ X) : y ∈ fixed (⊤ : Subgroup T) (Along φ X) ↔
      (show X from y) ∈ fixed φ.toMonoidHom.range X := by
    constructor
    · rintro h ⟨_, g, rfl⟩
      exact h ⟨g, trivial⟩
    · exact fun h g ↦ h ⟨_, g.1, rfl⟩
  obtain ⟨m, s, hs, h0⟩ := exists_vanishing K (relFixed L _) (relFixed_skeletonLT L hd _)
    (relFixed_finite L hfin _) (Y := Along φ X) φ j
    (fun _ _ ↦ rfl) hE (P := fun χ ↦ χ ≠ 1) (fun x hx hc _ ↦ by
      rw [mem_fixed] at hx
      obtain ⟨_, ⟨g, rfl⟩, hx⟩ := IsConcreteLE.not_le_iff_exists.1 hx
      obtain ⟨χ, h1, h2⟩ := exists_character_ne_one hc hx
      exact ⟨χ, fun h ↦ h1 (DFunLike.congr_fun h g), h2⟩)
  refine ⟨_, hs, annihilates_of_basePull_eq_zero ?_ h0⟩
  obtain ⟨R, w, hR, hw, h0, hfix, hD, h1⟩ :=
    (relFixed L φ.toMonoidHom.range).isGCofibration.exists_invariant_deformation
  exact isGCofibration_of_deformation (X := Along φ X) ⟨fun x : X ↦ (w x : ℝ),
    continuous_subtype_val.comp w.continuous⟩ R
    (fun g x ↦ congrArg Subtype.val (hw (φ g) x)) (fun x ↦ (w x).2.1)
    (fun x ↦ (hE x).trans ((hD x).symm.trans Subtype.ext_iff)) (fun t g x ↦ hR (φ g) t x) h0
    (fun t x hx ↦ hfix t x ((hE x).1 hx)) fun x hx ↦ (hE _).2 (h1 1 x (w x).2.2 hx)

end Complex

/-! ### The rank -/

section Rank

variable {F : Type} [TopologicalSpace F] [MulAction (Fin n → Circle) F]
  [ContinuousSMul (Fin n → Circle) F]

/-- Relations with coefficients in an extension ring between linearly independent vectors are
trivial. -/
theorem eq_zero_of_sum_tmul {ι R V : Type*} [Fintype ι] [CommRing R] [Algebra K R] [AddCommGroup V]
    [Module K V] {v : ι → V} (hv : LinearIndependent K v) {r : ι → R}
    (h : ∑ i, r i ⊗ₜ[K] v i = 0) (i : ι) : r i = 0 := by
  let b := Algebra.TensorProduct.basis R (Module.Basis.sumExtend hv)
  have hb := (b.linearIndependent.comp Sum.inl Sum.inl_injective)
  refine Fintype.linearIndependent_iff.1 hb r ?_ i
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
  change r i • Algebra.TensorProduct.basis R (Module.Basis.sumExtend hv) (Sum.inl i) = _
  rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine congrArg (r i ⊗ₜ[K] ·) ?_
  rw [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]
  rfl

omit [ContinuousSMul (Fin n → Circle) F] in
theorem coneConnecting_eq_zero_iff_mem_span {j : ℕ} {x : CohomologyGroup K (of F) j} :
    coneConnecting (k := K) T F j x = 0 ↔
      cohomologyOf j x ∈ Submodule.span K {(1 : CohomologyRing K (of F))} := by
  let f : of F ⟶ of (BorelDimension.Cone F) := (coneBaseIso T F).inv ≫ (conePairTop T F).map
  refine (coneConnecting_eq_zero_iff T F).trans ?_
  rw [Submodule.mem_span_singleton]
  change (∃ y, TopCat.singularCohomologyMap f j y = x) ↔ _
  constructor
  · rintro ⟨y, rfl⟩
    cases j with
    | zero =>
      obtain ⟨c, rfl⟩ := exists_smul_one (k := K) y
      refine ⟨c, ?_⟩
      refine Eq.trans ?_ (congrArg (cohomologyOf 0) (singularCohomologyMap_smul_one f c)).symm
      rw [map_smul]
      exact congrArg _ cohomologyOf_one.symm
    | succ j =>
      have := subsingleton_cone (k := K) F (j + 1) j.succ_ne_zero
      exact ⟨0, by rw [Subsingleton.elim y 0, map_zero, map_zero, zero_smul]⟩
  · rintro ⟨c, hc⟩
    rw [← cohomologyOf_one, ← map_smul] at hc
    cases j with
    | zero =>
      have h1 := DirectSum.of_injective (β := CohomologyGroup K (of F)) 0 hc
      exact ⟨c • (of (BorelDimension.Cone F)).singularCohomologyZeroOne,
        (singularCohomologyMap_smul_one f c).trans h1⟩
    | succ j =>
      have h1 := DFunLike.congr_fun hc (j + 1)
      have h2 : (0 : CohomologyGroup K (of F) (j + 1)) = x :=
        (DirectSum.of_eq_of_ne _ _ _ j.succ_ne_zero).symm.trans
            (h1.trans (DirectSum.of_eq_same _ _))
      exact ⟨0, by rw [map_zero, h2]⟩

/-- **The argument with the rank.** Let the torus act trivially on `F`, let `f : F → X` be an
equivariant map, and let `X` have a Thom class. If a nonzero element of `H^*(BT; K)` annihilates the
kernel and the cokernel of `H^*(X_T) → H^*(F_T)`, then `F` is a cohomology sphere or empty. -/
theorem isShiftedSphere_of_trivial [CharZero K] (hF : ∀ (g : T) (x : F), g • x = x)
    {f : EquivariantMap T F X} {s : BaseRing K n} (hs : Annihilates s f)
    (hs0 : s ∈ classes K fun χ : T →ₜ* Circle ↦ χ ≠ 1) {d : ℕ}
    {t : PairCohomology.Group K (conePair n X) d} (ht : IsThom d t) :
    ∃ r, IsShiftedSphere K F r := by
  have hs1 : s ≠ 0 := ne_zero_of_mem_characterDenominators hs0
  have hz {x y : BaseRing K n} (hx : x ≠ 0) (h : x * y = 0) : y = 0 := by
    obtain ⟨P, rfl⟩ := (torusRingEquiv K n).surjective x
    obtain ⟨Q, rfl⟩ := (torusRingEquiv K n).surjective y
    rw [← map_mul, map_eq_zero_iff _ (torusRingEquiv K n).injective] at h
    rw [map_ne_zero_iff _ (torusRingEquiv K n).injective] at hx
    rw [(mul_eq_zero.1 h).resolve_left hx, map_zero]
  rcases isEmpty_or_nonempty F with he | ⟨⟨x₀⟩⟩
  · exact ⟨0, Or.inl ⟨rfl, he⟩⟩
  obtain ⟨e, he⟩ := exists_trivialTensorEquiv hF K
  have he1 (r : BaseRing K n) : e (r ⊗ₜ 1) = baseMap K n F r := by rw [he, map_one, mul_one]
  -- the connecting map on the classes of the fixed point set
  let β (x : CohomologyRing K (of F)) : Rel K n F := connect K n F (e (1 ⊗ₜ x))
  have hβ (r : BaseRing K n) (x : CohomologyRing K (of F)) :
      r • β x = connect K n F (e (r ⊗ₜ x)) := by
    rw [← map_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hbase (w : Rel K n F) : toBase K n F w = 0 := by
    obtain ⟨σ, hσ⟩ := exists_section_of_fixedPoint (k := n) (X := F) ⟨x₀, fun g ↦ hF g x₀⟩
    have h1 := baseMap_eq_zero_iff.2 ⟨w, rfl⟩
    have h2 := congrArg (cohomologyRingMap (ofHom σ)) h1
    rw [map_zero] at h2
    refine Eq.trans ?_ h2
    refine Eq.trans ?_ (cohomologyRingMap_comp (ofHom σ) (ofHom (JoinBorel.proj T F)) _)
    have h3 : ofHom σ ≫ ofHom (JoinBorel.proj T F) = 𝟙 _ := congrArg ofHom hσ
    rw [h3, cohomologyRingMap_id]
  -- there is a class that is not constant
  obtain ⟨j, b, hb⟩ : ∃ j, ∃ b : CohomologyGroup K (of F) j,
      cohomologyOf j b ∉ Submodule.span K {(1 : CohomologyRing K (of F))} := by
    by_contra! h
    have h1 (x : CohomologyRing K (of F)) : ∃ c : K, c • (1 : CohomologyRing K (of F)) = x := by
      refine Submodule.mem_span_singleton.1 ?_
      induction x using DirectSum.induction_on with
      | zero => exact zero_mem _
      | of j x => exact h j x
      | add x y hx hy => exact add_mem hx hy
    have h2 (w : Rel K n F) : w = 0 := by
      obtain ⟨z, rfl⟩ := toBase_eq_zero_iff.1 (hbase w)
      obtain ⟨z, rfl⟩ := e.surjective z
      induction z using TensorProduct.inductionOn with
      | tmul r x =>
        obtain ⟨c, rfl⟩ := h1 x
        rw [← TensorProduct.smul_tmul, he1]
        exact connect_eq_zero_iff.2 ⟨_, rfl⟩
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    have h3 := smul_eq_zero_of_relMap hs (h2 (relMap K f (PairCohomology.of d t)))
    exact hs1 (ht.1 (h3.trans (zero_smul _ _).symm))
  -- every other class is a combination of it and a constant
  have hzero {x : BaseRing K n ⊗[K] CohomologyRing K (of F)}
      (h : connect K n F (e x) = 0) : ∃ q : BaseRing K n, x = q ⊗ₜ 1 := by
    obtain ⟨q, hq⟩ := connect_eq_zero_iff.1 h
    exact ⟨q, e.injective (hq.symm.trans (he1 q).symm)⟩
  have hdep (x : CohomologyRing K (of F)) :
      x ∈ Submodule.span K {cohomologyOf j b, (1 : CohomologyRing K (of F))} := by
    by_contra h
    have h10 : (1 : CohomologyRing K (of F)) ≠ 0 := fun h0 ↦ by
      have h2 : cohomologyOf j b = 0 := by rw [← mul_one (cohomologyOf j b), h0, mul_zero]
      exact hb (h2 ▸ zero_mem _)
    have hli : LinearIndependent K ![x, cohomologyOf j b, 1] := by
      refine linearIndependent_finCons.2 ⟨linearIndependent_finCons.2
        ⟨linearIndependent_unique_iff.2 h10, ?_⟩, ?_⟩
      · rwa [Matrix.range_cons, Matrix.range_empty, union_empty]
      · rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
          singleton_union]
    have hrel {r r' : BaseRing K n} (h : r • β x = r' • β (cohomologyOf j b)) : r = 0 ∧ r' = 0 := by
      rw [hβ, hβ, ← sub_eq_zero, ← map_sub, ← map_sub] at h
      obtain ⟨q, hq⟩ := hzero h
      have h1 := eq_zero_of_sum_tmul (R := BaseRing K n) hli (r := ![r, -r', -q]) (by
        rw [Fin.sum_univ_three]
        change r ⊗ₜ x + (-r') ⊗ₜ cohomologyOf j b + (-q) ⊗ₜ 1 = 0
        rw [TensorProduct.neg_tmul, TensorProduct.neg_tmul, ← sub_eq_add_neg, ← sub_eq_add_neg, hq,
          sub_self])
      exact ⟨h1 0, neg_eq_zero.1 (h1 1)⟩
    obtain ⟨v, hv⟩ := exists_relMap_eq hs (β x)
    obtain ⟨a, rfl⟩ := ht.2 v
    obtain ⟨v, hv'⟩ := exists_relMap_eq hs (β (cohomologyOf j b))
    obtain ⟨a', rfl⟩ := ht.2 v
    simp only [map_smul] at hv hv'
    have h2 := hrel (r := a' * (s * s)) (r' := a * (s * s)) (by
      rw [mul_smul a', mul_smul a, ← hv, ← hv', smul_smul, smul_smul, mul_comm])
    have h3 : a' = 0 := hz hs1 (hz hs1 (by rw [← h2.1]; ring))
    rw [h3, zero_smul] at hv'
    have h4 := hrel (r := 0) (r' := s * s) (by rw [zero_smul, hv'])
    exact hs1 (hz hs1 h4.2)
  -- the generator of the cohomology of the cone pair
  have hker {i : ℕ} {x : CohomologyGroup K (of F) i} {c : K} (h : cohomologyOf i x -
      c • cohomologyOf j b ∈ Submodule.span K {(1 : CohomologyRing K (of F))}) (hij : i ≠ j) :
      cohomologyOf i x ∈ Submodule.span K {(1 : CohomologyRing K (of F))} := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    have h1 := congrArg (fun z : CohomologyRing K (of F) ↦ cohomologyOf j (z j)) ha
    have h2 : cohomologyOf j (cohomologyOf i x j) = 0 := by
      rw [show cohomologyOf i x j = 0 from DirectSum.of_eq_of_ne _ _ _ hij.symm, map_zero]
    have h3 : cohomologyOf j ((c • cohomologyOf j b : CohomologyRing K (of F)) j) =
        c • cohomologyOf j b := by
      rw [← map_smul, show cohomologyOf j (c • b) j = c • b from DirectSum.of_eq_same _ _]
    have h4 : cohomologyOf j ((a • (1 : CohomologyRing K (of F))) j) ∈
        Submodule.span K {(1 : CohomologyRing K (of F))} := by
      rw [← cohomologyOf_one, ← map_smul]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [show cohomologyOf 0 (a • cohomologyOne) 0 = a • cohomologyOne from
          DirectSum.of_eq_same _ _, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [show cohomologyOf 0 (a • cohomologyOne) j = 0 from DirectSum.of_eq_of_ne _ _ _ hj,
          map_zero]
        exact zero_mem _
    have h5 : c • cohomologyOf j b ∈ Submodule.span K {(1 : CohomologyRing K (of F))} := by
      have h6 : cohomologyOf j ((cohomologyOf i x - c • cohomologyOf j b) j) =
          -(c • cohomologyOf j b) := by
        rw [DirectSum.sub_apply, map_sub, h2, h3, zero_sub]
      rw [← neg_neg (c • cohomologyOf j b), ← h6, ← ha]
      exact neg_mem h4
    rw [← sub_add_cancel (cohomologyOf i x) (c • cohomologyOf j b)]
    exact add_mem h h5
  have hdep' {i : ℕ} (x : CohomologyGroup K (of F) i) : ∃ c : K, cohomologyOf i x -
      c • cohomologyOf j b ∈ Submodule.span K {(1 : CohomologyRing K (of F))} := by
    obtain ⟨c, c', h⟩ := Submodule.mem_span_pair.1 (hdep (cohomologyOf i x))
    refine ⟨c, ?_⟩
    rw [← h, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨j + 1, (isShiftedSphere_iff T).2 ⟨coneConnecting T F j b, isGenerator_of
    (fun h ↦ hb (coneConnecting_eq_zero_iff_mem_span.1 h)) (fun v ↦ ?_) fun p hp ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := coneConnecting_surjective T F j v
    obtain ⟨c, hc⟩ := hdep' x
    refine ⟨c, ?_⟩
    rw [← map_smul, ← map_sub, ← coneConnecting_eq_zero_iff_mem_span (n := n), map_sub,
      map_smul, sub_eq_zero] at hc
    exact hc.symm
  · have : Nonempty F := ⟨x₀⟩
    cases p with
    | zero => exact subsingleton_conePair_zero T F
    | succ i =>
      refine subsingleton_of_forall_eq 0 fun v ↦ ?_
      obtain ⟨x, rfl⟩ := coneConnecting_surjective T F i v
      obtain ⟨c, hc⟩ := hdep' x
      exact coneConnecting_eq_zero_iff_mem_span.2 (hker hc fun h ↦ hp (congrArg _ h))

end Rank

/-- **Fixed point sets of tori on cohomology spheres.** Let `X` be a `T`-complex of bounded
dimension with finitely many isotropy groups and `K` a field of characteristic zero. If `X` is a
cohomology sphere over `K` and `H` is the image of a continuous homomorphism `T → T`, then `X^H` is
a cohomology sphere over `K` or empty. -/
theorem exists_isShiftedSphere_fixed [CharZero K] (L : GCWComplex T (univ : Set X)) {d : ℕ}
    (hd : L.skeletonLT d = univ) (hfin : (range (stabilizer T : X → Subgroup T)).Finite) {e : ℕ}
    (hX : IsShiftedSphere K X e) (φ : T →ₜ* T) {H : Subgroup T} (hφ : φ.toMonoidHom.range = H) :
    ∃ r, IsShiftedSphere K (fixed H X) r := by
  obtain ⟨s, hs, ha⟩ := exists_annihilates_along (K := K) L hd hfin φ
  have hX' : IsShiftedSphere K (Along φ X) e := hX
  obtain ⟨u, hu⟩ := (isShiftedSphere_iff T).1 hX'
  obtain ⟨t, ht⟩ := exists_isThomClass hu
  obtain ⟨r, hr⟩ := isShiftedSphere_of_trivial
    (F := fixed (⊤ : Subgroup T) (Along φ X)) (fun g x ↦ Subtype.ext (x.2 ⟨g, trivial⟩)) ha hs
      (isThom_of_isThomClass ht)
  subst hφ
  refine ⟨r, hr.of_homeomorph (Homeomorph.setCongr (X := X) (Set.ext fun x ↦ ⟨?_, ?_⟩))⟩
  · rintro h ⟨_, g, rfl⟩
    exact h ⟨g, trivial⟩
  · exact fun h g ↦ h ⟨_, g.1, rfl⟩

/-- A subtorus of codimension one is the image of a continuous homomorphism `T → T`. -/
theorem exists_hom_range_eq (H : BorelFormula.Subtorus n) :
    ∃ φ : T →ₜ* T, φ.toMonoidHom.range = H.1 := by
  obtain ⟨x, hx⟩ := Cech.exists_sum_mul_eq_gcd (BorelFormula.weight H) Finset.univ
  rw [BorelFormula.weight_primitive] at hx
  refine ⟨⟨Cech.torusRetraction (BorelFormula.weight H) x, Cech.continuous_torusRetraction _ _⟩,
    (Cech.range_torusRetraction ?_).trans (BorelFormula.weight_ker H)⟩
  rw [← hx]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end TopComb.TorusEuler
