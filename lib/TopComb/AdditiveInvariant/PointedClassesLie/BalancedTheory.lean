module

public import TopComb.Mackey.OrdinaryTheoryLie.OrbitTheories
public import TopComb.AdditiveInvariant.PointedClasses.FiniteTypeOrbits

/-!
# The homology of orbit spaces of products with a fixed space

Let `W` be a topological group and `F` a `W`-space. The functor
`(X, A) ↦ ((X × F)/W, (A × F)/W)` from pairs of `W`-spaces to pairs of spaces is compatible with
subspaces, homotopies and excision (`PairPullback.balanced`). Hence
`(X, A) ↦ H_*((X × F)/W, (A × F)/W; ℤ)` is an equivariant homology theory for `W`
(`balancedHomology`). Its value on `W` is `H_*(F; ℤ)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction unitInterval

namespace TopComb

universe u

section Pullback

variable {W : Type u} [Group W] [TopologicalSpace W] (F : Type u) [TopologicalSpace F]
  [MulAction W F] [ContinuousConstSMul W F]

/-- The orbit space `(X × F)/W`. -/
abbrev BalancedOrbits (W : Type u) [Group W] (X F : Type u) [MulAction W X] [MulAction W F] :
    Type u := orbitRel.Quotient W (X × F)

namespace BalancedOrbits

variable {F} {X Y : Type u} [TopologicalSpace X] [MulAction W X] [ContinuousSMul W X]
  [TopologicalSpace Y] [MulAction W Y] [ContinuousSMul W Y]

/-- The class of `(x, a)` in `(X × F)/W`. -/
def mk (W : Type u) [Group W] {X F : Type u} [MulAction W X] [MulAction W F] (p : X × F) :
    BalancedOrbits W X F := Quotient.mk _ p

omit [TopologicalSpace W] [TopologicalSpace F] [ContinuousConstSMul W F] [TopologicalSpace X]
  [ContinuousSMul W X] in
/-- Two points of `X × F` have the same class if and only if they lie in one orbit. -/
theorem mk_eq_mk_iff {p q : X × F} : mk W p = mk W q ↔ ∃ w : W, w • q = p :=
  Quotient.eq

omit [TopologicalSpace W] [TopologicalSpace F] [ContinuousConstSMul W F] [TopologicalSpace X]
  [ContinuousSMul W X] in
/-- The projection onto the balanced product is surjective. -/
theorem mk_surjective : Function.Surjective (mk W : X × F → BalancedOrbits W X F) :=
  Quotient.mk_surjective

/-- The projection onto the balanced product is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk W : X × F → BalancedOrbits W X F) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- The map `(X × F)/W → (Y × F)/W` induced by a `W`-map `X → Y`. -/
def map (f : EquivariantMap W X Y) : C(BalancedOrbits W X F, BalancedOrbits W Y F) where
  toFun := Quotient.map (fun p => (f p.1, p.2)) (by
    rintro _ q ⟨w, rfl⟩
    exact ⟨w, Prod.ext (f.map_smul w q.1).symm rfl⟩)
  continuous_toFun := isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (isOpenQuotientMap_mk.continuous.comp ((f.continuous.comp continuous_fst).prodMk
      continuous_snd))

/-- The values of the map of balanced products induced by an equivariant map. -/
theorem map_mk (f : EquivariantMap W X Y) (p : X × F) :
    map f (mk W p) = mk W (f p.1, p.2) := rfl

/-- The subspace `(A × F)/W` of `(X × F)/W`. -/
def sub (A : SubMulAction W X) : Set (BalancedOrbits W X F) :=
  {z | Quotient.liftOn' z (fun p => p.1 ∈ A) (by
    rintro _ q ⟨w, rfl⟩
    exact propext (A.smul_mem_iff' w))}

omit [TopologicalSpace W] [TopologicalSpace F] [ContinuousConstSMul W F] [TopologicalSpace X]
  [ContinuousSMul W X] in
/-- A class lies in the balanced product of an invariant subspace if and only if its first component
lies in the subspace. -/
theorem mk_mem_sub {A : SubMulAction W X} {p : X × F} : mk W p ∈ sub A ↔ p.1 ∈ A := Iff.rfl

/-- The inclusion of an invariant subspace maps its balanced product into the subspace of the
balanced product. -/
theorem map_subtype_mem (A : SubMulAction W X) (z : BalancedOrbits W A F) :
    map (⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl⟩ : EquivariantMap W A X) z ∈
      sub (F := F) A := by
  obtain ⟨p, rfl⟩ := mk_surjective z
  exact p.1.2

/-- `(A × F)/W` as a space is the subspace of `(X × F)/W`. -/
def subHomeomorph (A : SubMulAction W X) : BalancedOrbits W A F ≃ₜ sub (F := F) A :=
  let f : BalancedOrbits W A F → sub (F := F) A := fun z =>
    ⟨_, map_subtype_mem A z⟩
  have hf : Continuous f := (ContinuousMap.continuous _).subtype_mk _
  have hinj : Function.Injective f := by
    intro z z' h
    obtain ⟨p, rfl⟩ := mk_surjective z
    obtain ⟨q, rfl⟩ := mk_surjective z'
    obtain ⟨w, hw⟩ := mk_eq_mk_iff.1 (congrArg Subtype.val h)
    have h1 : w • (q.1.1 : X) = p.1.1 := congrArg Prod.fst hw
    have h2 : w • q.2 = p.2 := congrArg Prod.snd hw
    exact mk_eq_mk_iff.2 ⟨w, Prod.ext (Subtype.ext h1) h2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨p, rfl⟩ := mk_surjective z
    exact ⟨mk W (⟨p.1, hz⟩, p.2), rfl⟩
  have hopen : IsOpenMap f := by
    intro U hU
    have hq := (isOpenQuotientMap_mk (W := W) (X := X) (F := F)).restrictPreimage (sub A)
    have he : f '' U = ((sub A).restrictPreimage (mk W)) ''
        ((fun p : (mk W : X × F → _) ⁻¹' sub A => ((⟨p.1.1, p.2⟩ : A), p.1.2)) ⁻¹'
          (mk W ⁻¹' U)) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨p, rfl⟩ := mk_surjective y
        exact ⟨⟨(p.1.1, p.2), p.1.2⟩, hy, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩
    rw [he]
    refine hq.isOpenMap _ ((hU.preimage isOpenQuotientMap_mk.continuous).preimage ?_)
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hf hopen

/-- The values of the homeomorphism for the balanced product of an invariant subspace. -/
theorem subHomeomorph_mk (A : SubMulAction W X) (p : A × F) :
    (subHomeomorph A (mk W p) : BalancedOrbits W X F) = mk W (p.1.1, p.2) := rfl

end BalancedOrbits

open BalancedOrbits

/-- The pair `((X × F)/W, (A × F)/W)`. -/
abbrev balancedObj (P : GTopPair W) : GSpacePair PUnit.{u + 1} where
  carrier := BalancedOrbits W P.carrier F
  action := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  continuousAction := ⟨fun _ => continuous_id⟩
  sub := BalancedOrbits.sub P.sub
  smul_mem _ _ hx := hx

/-- The map of the pairs `((X × F)/W, (A × F)/W)` induced by a `W`-map of pairs. -/
abbrev balancedObjMap {P Q : GTopPair W} (f : P ⟶ Q) : balancedObj F P ⟶ balancedObj F Q where
  toMap := BalancedOrbits.map f.toMap
  map_smul _ _ := rfl
  mapsTo {x} hx := by
    obtain ⟨p, rfl⟩ := mk_surjective x
    exact f.mapsTo _ hx

/-- **The functor `(X, A) ↦ ((X × F)/W, (A × F)/W)`** is compatible with subspaces, homotopies and
excision. -/
def PairPullback.balanced : PairPullback W PUnit.{u + 1} where
  F :=
    { obj := balancedObj F
      map := balancedObjMap F
      map_id := fun P => GSpacePair.hom_ext fun x => by
        obtain ⟨p, rfl⟩ := mk_surjective x
        rfl
      map_comp := fun f g => GSpacePair.hom_ext fun x => by
        obtain ⟨p, rfl⟩ := mk_surjective x
        rfl }
  subIso P :=
    { hom := ⟨⟨subHomeomorph P.sub, (subHomeomorph P.sub).continuous⟩, fun _ _ => rfl,
        fun {x} h => by
        obtain ⟨p, rfl⟩ := mk_surjective x
        exact h.elim⟩
      inv := ⟨⟨(subHomeomorph P.sub).symm, (subHomeomorph P.sub).symm.continuous⟩,
        fun _ _ => rfl, fun h => h.elim⟩
      hom_inv_id := by
        refine GSpacePair.hom_ext fun x => ?_
        exact (subHomeomorph P.sub).symm_apply_apply x
      inv_hom_id := by
        refine GSpacePair.hom_ext fun x => ?_
        exact (subHomeomorph P.sub).apply_symm_apply x }
  spaceIso P :=
    { hom := ⟨ContinuousMap.id _, fun _ _ => rfl, fun {x} h => by
        obtain ⟨p, rfl⟩ := mk_surjective x
        exact h.elim⟩
      inv := ⟨ContinuousMap.id _, fun _ _ => rfl, fun h => h.elim⟩ }
  sub_naturality {P Q} f := by
    refine GSpacePair.hom_ext fun x => ?_
    obtain ⟨y, rfl⟩ := (subHomeomorph P.sub).surjective x
    refine (subHomeomorph Q.sub).injective ?_
    refine ((subHomeomorph Q.sub).apply_symm_apply _).trans ?_
    change _ = subHomeomorph Q.sub (BalancedOrbits.map _ ((subHomeomorph P.sub).symm
      (subHomeomorph P.sub y)))
    rw [Homeomorph.symm_apply_apply]
    obtain ⟨p, rfl⟩ := mk_surjective y
    rfl
  incl_comp P := by
    refine GSpacePair.hom_ext fun x => ?_
    obtain ⟨y, rfl⟩ := (subHomeomorph P.sub).surjective x
    change BalancedOrbits.map _ ((subHomeomorph P.sub).symm (subHomeomorph P.sub y)) =
      (subHomeomorph P.sub y).1
    rw [Homeomorph.symm_apply_apply]
    rfl
  proj_comp P := by
    refine GSpacePair.hom_ext fun x => ?_
    obtain ⟨p, rfl⟩ := mk_surjective x
    rfl
  homotopy {P Q f₀ f₁} := by
    rintro ⟨H, h0, h1, hG, hs⟩
    let m : Q.carrier × F → BalancedOrbits W Q.carrier F := BalancedOrbits.mk W
    let Φ : BalancedOrbits W P.carrier F × I → BalancedOrbits W Q.carrier F := fun p =>
      Quotient.liftOn' p.1 (fun q => m (H (p.2, q.1), q.2)) (by
        rintro _ q ⟨w, rfl⟩
        refine mk_eq_mk_iff.2 ⟨w, ?_⟩
        exact Prod.ext (hG p.2 w q.1).symm rfl)
    have hq : IsQuotientMap (Prod.map (BalancedOrbits.mk W : P.carrier × F → _) (id : I → I)) :=
      (isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
    have hΦ : Continuous Φ := hq.continuous_iff.2 (isOpenQuotientMap_mk.continuous.comp
      ((H.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
        (continuous_snd.comp continuous_fst)))
    refine ⟨⟨⟨Φ, hΦ⟩, fun _ _ => rfl, fun {x} hx => ?_⟩, GSpacePair.hom_ext fun x => ?_,
      GSpacePair.hom_ext fun x => ?_⟩
    · obtain ⟨z, t⟩ := x
      obtain ⟨p, rfl⟩ := mk_surjective z
      exact hs t p.1 hx
    · obtain ⟨p, rfl⟩ := mk_surjective x
      exact congrArg (fun y => m (y, p.2)) (h0 p.1)
    · obtain ⟨p, rfl⟩ := mk_surjective x
      exact congrArg (fun y => m (y, p.2)) (h1 p.1)
  excision P S hS := by
    let A : Set (BalancedOrbits W P.carrier F) := (BalancedOrbits.sub S)ᶜ
    let m : P.carrier × F → BalancedOrbits W P.carrier F := BalancedOrbits.mk W
    let e₀ : BalancedOrbits W S F ≃ₜ {x : BalancedOrbits W P.carrier F // x ∉ A} :=
      (subHomeomorph S).trans (Homeomorph.setCongr (compl_compl _).symm)
    have he₀ : ∀ p : S × F, (e₀ (BalancedOrbits.mk W p)).1 = m (p.1.1, p.2) := fun _ => rfl
    refine ⟨A, fun _ _ hx => hx,
      { hom := ⟨⟨e₀, e₀.continuous⟩, fun _ _ => rfl, fun {x} h => by
          obtain ⟨p, rfl⟩ := mk_surjective x
          exact h⟩
        inv := ⟨⟨e₀.symm, e₀.symm.continuous⟩, fun _ _ => rfl, fun {x} h => by
          obtain ⟨y, rfl⟩ := e₀.surjective x
          obtain ⟨p, rfl⟩ := mk_surjective y
          change e₀.symm (e₀ (BalancedOrbits.mk W p)) ∈ _
          rw [e₀.symm_apply_apply]
          exact h⟩
        hom_inv_id := by
          refine GSpacePair.hom_ext fun x => ?_
          exact e₀.symm_apply_apply x
        inv_hom_id := by
          refine GSpacePair.hom_ext fun x => ?_
          exact e₀.apply_symm_apply x }, ?_, ?_⟩
    · have hq := isOpenQuotientMap_mk (W := W) (X := P.carrier) (F := F)
      intro z hz
      obtain ⟨p, rfl⟩ := mk_surjective z
      have h1 : p ∈ closure (m ⁻¹' A) := by
        rw [← hq.isOpenMap.preimage_closure_eq_closure_preimage hq.continuous]
        exact hz
      have h2 : p.1 ∈ interior (P.sub : Set P.carrier) := hS
        (closure_mono (show Prod.fst '' (m ⁻¹' A : Set (P.carrier × F)) ⊆ _ by
          rintro _ ⟨q, hq, rfl⟩
          exact hq) (image_closure_subset_closure_image continuous_fst ⟨p, h1, rfl⟩))
      refine mem_interior.2 ⟨m '' (Prod.fst ⁻¹' interior (P.sub : Set P.carrier)), ?_,
        hq.isOpenMap _ (isOpen_interior.preimage continuous_fst), ⟨p, h2, rfl⟩⟩
      rintro _ ⟨q, hq', rfl⟩
      exact interior_subset (s := (P.sub : Set P.carrier)) hq'
    · refine GSpacePair.hom_ext fun x => ?_
      obtain ⟨p, rfl⟩ := mk_surjective x
      rfl

end Pullback

/-! ### Integral homology -/

variable (W : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]

/-- Integral singular homology as a homology theory for pairs of spaces; the pair `(S, S')` is
considered as the pair of `W`-spaces `W/W × (S, S')`. -/
abbrev pairHomology : EquivariantHomologyTheory.{0, 0} PUnit.{1} :=
  (integralFixedPointHomology (⊥ : Subgroup W)).orbitTheory ⊤

/-- The homology groups of a space are finitely generated in the theory `pairHomology W` if and only
if its integral singular homology groups are. -/
theorem finite_pairHomology_iff (T : GSpacePair PUnit.{1}) (hT : T.sub = ∅) :
    (∀ q, Module.Finite ℤ (((pairHomology W).h q).obj T)) ↔
      ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of T.carrier)) := by
  let h := integralFixedPointHomology (⊥ : Subgroup W)
  let e : GTopPair.ofSpace (OrbitProd (⊤ : Subgroup W) T.carrier) ≅ GTopPair.orbitPair ⊤ T :=
    { hom := ⟨⟨ContinuousMap.id _, fun _ _ => rfl⟩, fun _ hx => hx.elim⟩
      inv := ⟨⟨ContinuousMap.id _, fun _ _ => rfl⟩, fun p hp => by
        have hp : p.2 ∈ T.sub := hp
        rw [hT] at hp
        exact hp.elim⟩ }
  have h1 : (∀ q, Module.Finite ℤ (((pairHomology W).h q).obj T)) ↔
      h.IsFinitelyGenerated (GTopPair.ofSpace (OrbitProd (⊤ : Subgroup W) T.carrier)) :=
    (GHomologyTheory.IsFinitelyGenerated.congr e.hom fun q => h.bijective_map_iso q e).symm
  refine h1.trans ((isFinitelyGenerated_integralFixedPointHomology_iff _ _).trans ?_)
  have hs : Subsingleton (W ⧸ (⊤ : Subgroup W)) := QuotientGroup.subsingleton_quotient_top
  let f : fixedPoints (⊥ : Subgroup W) (OrbitProd (⊤ : Subgroup W) T.carrier) ≃ₜ T.carrier :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(((1 : W) : W ⧸ (⊤ : Subgroup W)), x),
        fun _ => Prod.ext (Subsingleton.elim _ _) rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := (OrbitProd.continuous_snd _ _).comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact forall_congr' fun n => ⟨finite_singH_congr f, finite_singH_congr f.symm⟩

variable {W} (F : Type) [TopologicalSpace F] [MulAction W F] [ContinuousConstSMul W F]

/-- **The homology theory `(X, A) ↦ H_*((X × F)/W, (A × F)/W; ℤ)`** for pairs of `W`-spaces. -/
def balancedHomology : GHomologyTheory.{0} W :=
  (pairHomology W).pullback (PairPullback.balanced F)

/-- `h_*(X)` is finitely generated in the theory `balancedHomology F` if and only if the integral
homology groups of `(X × F)/W` are finitely generated. -/
theorem isFinitelyGenerated_balancedHomology_iff (X : Type) [TopologicalSpace X] [MulAction W X]
    [ContinuousSMul W X] :
    (balancedHomology F).IsFinitelyGenerated (GTopPair.ofSpace (G := W) X) ↔
      ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of (BalancedOrbits W X F))) :=
  finite_pairHomology_iff W (balancedObj F (GTopPair.ofSpace (G := W) X))
    (eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨p, rfl⟩ := BalancedOrbits.mk_surjective x
      exact hx.elim)

variable (W) in
/-- The orbit space `(W × F)/W` is homeomorphic to `F`, by `(w, a) ↦ w⁻¹ a`. -/
def balancedOrbitsGroupHomeomorph [ContinuousSMul W F] : BalancedOrbits W W F ≃ₜ F where
  toFun := Quotient.lift (fun p : W × F => p.1⁻¹ • p.2) (by
    rintro _ q ⟨w, rfl⟩
    change (w * q.1)⁻¹ • w • q.2 = q.1⁻¹ • q.2
    rw [mul_inv_rev, mul_smul, inv_smul_smul])
  invFun a := BalancedOrbits.mk W (1, a)
  left_inv x := by
    obtain ⟨p, rfl⟩ := BalancedOrbits.mk_surjective x
    refine BalancedOrbits.mk_eq_mk_iff.2 ⟨p.1⁻¹, ?_⟩
    exact Prod.ext (inv_mul_cancel p.1) rfl
  right_inv a := (congrArg (· • a) inv_one).trans (one_smul W a)
  continuous_toFun := BalancedOrbits.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (continuous_fst.inv.smul continuous_snd)
  continuous_invFun := BalancedOrbits.isOpenQuotientMap_mk.continuous.comp
    (continuous_const.prodMk continuous_id)

/-- If the homology groups of `F` are finitely generated, then the groups `h_*(W)` of the theory
`balancedHomology F` are finitely generated. -/
theorem isFinitelyGenerated_balancedHomology_group [ContinuousSMul W F]
    (hF : ∀ n, Module.Finite ℤ ((singH n).obj (TopCat.of F))) :
    (balancedHomology F).IsFinitelyGenerated (GTopPair.ofSpace (G := W) W) :=
  (isFinitelyGenerated_balancedHomology_iff F W).2 fun n =>
    finite_singH_congr (balancedOrbitsGroupHomeomorph W F).symm (hF n)

end TopComb
