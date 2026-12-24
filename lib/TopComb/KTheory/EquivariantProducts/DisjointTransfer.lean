module

public import TopComb.KTheory.EquivariantPairs.FixedPointTransfer
public import TopComb.KTheory.EquivariantProducts.ReducedProduct

/-!
# The transfer of bundles for families of maps with disjoint supports

Let `S` be a finite discrete `G`-set and `K_G(S × P) → K_G(P)` the transfer of bundles along the
projection (`TopComb.BurnsideRing.pushK`).

* `pushK_of_graph`: if a class on `S × P` is zero outside of the graph of a `G`-map `a : P → S`,
  then its transfer is its restriction to the graph.
* `pushK_of_disjoint`: let `ψ_s : P → B`, `s ∈ S`, be an equivariant family of maps into a pointed
  space such that for each point `p` at most one of the points `ψ_s(p)` is not the base point, and
  let `φ(p)` be this point. For a class `w ∈ K̃_G(B)` the transfer of `ψ^* w` is `φ^* w`.

The second statement describes the effect of the collapse maps, which define the transfer in stable
equivariant theories, on bundles. Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987,
II.(9.16), Exercise 5, p. 168, and IV.10, p. 291.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set
open scoped MonoidalCategory Classical

universe u v w

namespace TopComb.BurnsideRing

open ContinuousBundle EquivariantStable EquivariantThom PointedGSpace

variable {G : Type u} [Group G] {S : Type} [MulAction G S] [Finite S] [TopologicalSpace S]
  [DiscreteTopology S] {P : Type v} [TopologicalSpace P] [MulAction G P]

/-! ### Classes on the graph of a map -/

section Graph

variable (a : P →[G] S) (ha : Continuous a)

/-- The characteristic function of the graph of a `G`-map `a : P → S`, as a subspace of
`S × P`. -/
def graphFunction : CutFunction G (S × P) where
  toFun z := if z.1 = a z.2 then 1 else 0
  continuous_toFun := (continuous_of_discreteTopology (f := fun t : S × S ↦
    (if t.1 = t.2 then 1 else 0 : ℂ))).comp (continuous_fst.prodMk (ha.comp continuous_snd))
  map_smul g z := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_left_cancel_iff]
  mul_self z := by split_ifs <;> simp

/-- The transfer of the class of the graph of a `G`-map `P → S` is the unit element. -/
theorem pushK_graphClass : pushK P S (graphFunction a ha).cutClass = 1 := by
  let χ := graphFunction a ha
  let T := trivial G (S × P)
  have hd {V W : FGModuleCat.{0} ℂ} (m : S → (V ⟶ W)) : MatrixContinuous fun p ↦ m (a p) :=
    fun l ↦ (continuous_of_discreteTopology (f := fun s ↦ l (m s))).comp ha
  let ι : (fromPointBundle ℂ G P).obj (𝟙_ (FDRep ℂ G)) ⟶
      (fromPointBundle ℂ G P).obj (pushRep S (𝟙_ (FDRep ℂ G))) :=
    homOfFun (V := 𝟙_ (FDRep ℂ G)) (W := pushRep S (𝟙_ (FDRep ℂ G)))
      (fun p ↦ FGModuleCat.ofHom (LinearMap.single ℂ (fun _ : S ↦ ℂ) (a p))) fun g p ↦ by
      refine FGModuleCat.hom_ext (LinearMap.ext_ring (funext fun t ↦ ?_))
      change (Pi.single (a (g • p)) 1 : S → ℂ) t = (Pi.single (a p) 1 : S → ℂ) (g⁻¹ • t)
      have h : g⁻¹ • t = a p ↔ t = a (g • p) := by rw [map_smul, inv_smul_eq_iff]
      simp only [Pi.single_apply, h]
  let π : (fromPointBundle ℂ G P).obj (pushRep S (𝟙_ (FDRep ℂ G))) ⟶
      (fromPointBundle ℂ G P).obj (𝟙_ (FDRep ℂ G)) :=
    homOfFun (V := pushRep S (𝟙_ (FDRep ℂ G))) (W := 𝟙_ (FDRep ℂ G))
      (fun p ↦ FGModuleCat.ofHom (LinearMap.proj (a p))) fun g p ↦ by
      refine FGModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
      change f (g⁻¹ • a (g • p)) = f (a p)
      rw [map_smul, inv_smul_smul]
  let A := (pushFunctor P S).obj (T.obj (𝟙_ (FDRep ℂ G)))
  let j : (trivial G P).obj (𝟙_ (FDRep ℂ G)) ⟶ A := liftHom _ _ ι
    (hd fun s ↦ FGModuleCat.ofHom (LinearMap.single ℂ (fun _ : S ↦ ℂ) s))
  let q : A ⟶ (trivial G P).obj (𝟙_ (FDRep ℂ G)) := liftHom _ _ π
    (hd (V := (pushRep S (𝟙_ (FDRep ℂ G))).V) (W := 𝟙_ (FGModuleCat ℂ)) fun s ↦
      FGModuleCat.ofHom (LinearMap.proj (R := ℂ) (φ := fun _ : S ↦ ℂ) s))
  obtain ⟨i, p, h1, h2⟩ := SplitK0.exists_idemImage χ.endo χ.endo_idem
  let R := pushFunctor (G := G) P S
  have h3 : R.map i ≫ R.map p = 𝟙 _ :=
    (R.map_comp _ _).symm.trans ((congrArg R.map h1).trans (R.map_id _))
  have h4 : R.map p ≫ R.map i = R.map χ.endo := (R.map_comp _ _).symm.trans (congrArg R.map h2)
  refine (pushK_of S _).trans ((SplitK0.of_eq_of_split h3 h4 (i' := j) (p' := q) ?_ ?_).trans
    CutFunction.of_trivial_unit)
  · refine hom_ext_onFibre fun x ↦ FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact Pi.single_eq_same (M := fun _ : S ↦ ℂ) (a x) 1
  · refine hom_ext_onFibre fun x ↦ FGModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun t ↦ ?_)
    let f' : S → ℂ := f
    change (Pi.single (a x) (f' (a x)) : S → ℂ) t = (if t = a x then 1 else 0 : ℂ) * f' t
    split_ifs with h
    · rw [h, Pi.single_eq_same, one_mul]
    · rw [Pi.single_eq_of_ne h, zero_mul]

/-- The inclusion of the graph of a `G`-map `a : P → S`. -/
def graphIncl : P →[G] S × P := ⟨fun p ↦ (a p, p), fun g p ↦ Prod.ext (a.map_smul g p) rfl⟩

omit [Finite S] [DiscreteTopology S] in
include ha in
theorem continuous_graphIncl : Continuous (graphIncl a) := ha.prodMk continuous_id

/-- The complement of the graph of a `G`-map `a : P → S`. -/
def graphCompl : SubMulAction G (S × P) := ⟨{z | z.1 ≠ a z.2}, fun g z hz h ↦ hz
  (smul_left_cancel g (h.trans (a.map_smul g z.2)))⟩

/-- The inclusion of the complement of the graph. -/
def graphComplIncl : graphCompl a →[G] S × P := ⟨Subtype.val, fun _ _ ↦ rfl⟩

omit [Finite S] [DiscreteTopology S] in
theorem continuous_graphComplIncl : Continuous (graphComplIncl a) := continuous_subtype_val

omit [Finite S] in
include ha in
theorem isClopenDecomposition_graph :
    IsClopenDecomposition (graphIncl a) (graphComplIncl a) := by
  have hs : IsClopen {z : S × P | z.1 = a z.2} :=
    (isClopen_discrete {t : S × S | t.1 = t.2}).preimage
      (continuous_fst.prodMk (ha.comp continuous_snd))
  have hr : Set.range (graphIncl a) = {z : S × P | z.1 = a z.2} :=
    Set.ext fun z ↦ ⟨by rintro ⟨x, rfl⟩; rfl, fun h ↦ ⟨z.2, Prod.ext h.symm rfl⟩⟩
  refine ⟨⟨?_, hr ▸ hs.isOpen⟩, hs.compl.isOpen.isOpenEmbedding_subtypeVal, ?_⟩
  · exact .of_comp (continuous_graphIncl a ha) continuous_snd .id
  · have h2 : Set.range (graphComplIncl a) = {z : S × P | z.1 = a z.2}ᶜ := Subtype.range_coe
    rw [hr, h2]
    exact isCompl_compl

/-- **The transfer of a class which is zero outside of the graph** of a `G`-map `P → S` is its
restriction to the graph. -/
theorem pushK_of_graph (z : ContinuousK G (S × P))
    (hz : pullContinuousK (graphComplIncl a) (continuous_graphComplIncl a) z = 0) :
    pushK P S z = pullContinuousK (graphIncl a) (continuous_graphIncl a ha) z := by
  have hd := isClopenDecomposition_graph a ha
  let χ := graphFunction a ha
  have h1 : pullContinuousK (graphIncl a) (continuous_graphIncl a ha) χ.cutClass = 1 := by
    let j' : P →ₑ[MonoidHom.id G] S × P := ⟨graphIncl a, (graphIncl a).map_smul'⟩
    refine (resK_id (graphIncl a) hd.left.continuous j' hd.left.continuous (fun _ ↦ rfl)
      _).symm.trans ?_
    exact χ.resK_cutClass_of_one j' hd.left.continuous fun y ↦ ite_eq_left rfl
  have h2 : z = sndK S (pullContinuousK (graphIncl a) (continuous_graphIncl a ha) z) *
      χ.cutClass := by
    refine eq_of_pull_eq hd ?_ ?_
    · rw [map_mul, h1, mul_one]
      exact ((pullContinuousK_comp (graphIncl a) (continuous_graphIncl a ha) (sndMap S P)
        continuous_snd _).symm.trans (pullContinuousK_id _)).symm
    · have h3 : pullContinuousK (graphComplIncl a) hd.right.continuous χ.cutClass = 0 := by
        let j' : graphCompl a →ₑ[MonoidHom.id G] S × P :=
          ⟨graphComplIncl a, (graphComplIncl a).map_smul'⟩
        refine (resK_id (graphComplIncl a) hd.right.continuous j' hd.right.continuous
          (fun _ ↦ rfl) _).symm.trans ?_
        exact χ.resK_cutClass_of_zero j' hd.right.continuous fun y ↦ ite_eq_right y.2
      rw [map_mul, h3, mul_zero]
      exact hz
  refine (congrArg (pushK P S) h2).trans ((pushK_mul S _ _).trans ?_)
  rw [pushK_graphClass, mul_one]

end Graph

/-! ### Base change -/

section Pullback

variable {Q : Type w} [TopologicalSpace Q] [MulAction G Q] {B : Type*} [TopologicalSpace B]
  [MulAction G B]

omit [DiscreteTopology S] in
/-- The transfer commutes with pullbacks: the statement for classes which are induced by maps
`S × P → B`. -/
theorem pull_pushK {f : Q →[G] P} {hf : Continuous f} {ψ : S × P →[G] B} {hψ : Continuous ψ}
    {ψ' : S × Q →[G] B} {hψ' : Continuous ψ'} (h : ∀ s q, ψ (s, f q) = ψ' (s, q))
    (w : ContinuousK G B) :
    pullContinuousK f hf (pushK P S (pullContinuousK ψ hψ w)) =
      pushK Q S (pullContinuousK ψ' hψ' w) := by
  let f' : Q →ₑ[MonoidHom.id G] P := ⟨f, f.map_smul'⟩
  let k : S × Q →ₑ[MonoidHom.id G] S × P := ⟨fun z ↦ (z.1, f z.2), fun g z ↦
    Prod.ext rfl (f.map_smul g z.2)⟩
  have hk : Continuous k := continuous_fst.prodMk (hf.comp continuous_snd)
  refine (resK_id f hf f' hf (fun _ ↦ rfl) _).symm.trans ((resK_pushK S f' hf k hk
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _).trans (congrArg _ ?_))
  let k' : S × Q →[G] S × P := ⟨k, k.map_smul'⟩
  refine (resK_id k' hk k hk (fun _ ↦ rfl) _).trans ?_
  exact pull_pull (f := k') (hf := hk) (g := ψ) (hg := hψ) (fun z ↦ h z.1 z.2) w

end Pullback

/-- The pullback of an element of `K̃_G(B)` along a map to the base point is zero. -/
theorem pull_reduced_eq_zero {B : PointedGSpace.{w} G} (y : reducedContinuousK B) (f : P →[G] B)
    (hf : Continuous f) (h : ∀ p, f p = B.pt) : pullContinuousK f hf y.1 = 0 := by
  let c : P →[G] PUnit.{1} := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩
  refine (pull_pull (f := c) (hf := continuous_const) (g := baseMap B) (hg := continuous_const)
    (k := f) (hk := hf) (fun p ↦ (h p).symm) y.1).symm.trans ?_
  exact (congrArg _ (mem_reducedContinuousK.1 y.2)).trans (map_zero _)

/-! ### Families with disjoint supports -/

section Wedge

variable (S) (B : PointedGSpace.{w} G)

/-- The pointed `G`-map `S₊ ∧ B → B`, `s ∧ b ↦ b`. -/
def wedgeFold : (withBasepoint G S).smash B ⟶ B :=
  ⟨⟨Smash.liftMap (withBasepoint G S).smul_pt B.smul_pt (t₀ := B.pt)
    (fun a b ↦ Sum.elim (fun _ ↦ b) (fun _ ↦ B.pt) (show S ⊕ Unit from a))
    (by
      refine continuous_prod_of_discrete_left (α := S ⊕ Unit) |>.2 ?_
      rintro (s | _)
      · exact continuous_id
      · exact continuous_const)
    (fun _ ↦ rfl) (by rintro (s | _) <;> rfl), fun g z ↦ by
      obtain ⟨a, b, rfl⟩ := smk_surjective z
      obtain s | _ := (show S ⊕ Unit from a)
      · rfl
      · exact (B.smul_pt g).symm⟩, rfl⟩

/-- The component `S₊ ∧ B → B` of `s ∈ S`: it is `t ∧ b ↦ b` for `t = s` and constant for
`t ≠ s`. -/
def wedgeProjFun (s : S) : C((withBasepoint G S).smash B, B) :=
  Smash.liftMap (withBasepoint G S).smul_pt B.smul_pt (t₀ := B.pt)
    (fun a b ↦ Sum.elim (fun t ↦ if s = t then b else B.pt) (fun _ ↦ B.pt) (show S ⊕ Unit from a))
    (by
      refine continuous_prod_of_discrete_left (α := S ⊕ Unit) |>.2 ?_
      rintro (t | _)
      · by_cases h : s = t
        · exact continuous_id.congr fun b ↦ (ite_eq_left h).symm
        · exact continuous_const.congr fun b ↦ (ite_eq_right h).symm
      · exact continuous_const)
    (fun _ ↦ rfl) (by
      rintro (t | _)
      · exact ite_self _
      · rfl)

/-- The components of `S₊ ∧ B` as a map `S × (S₊ ∧ B) → B`. -/
def wedgeProj : S × (withBasepoint G S).smash B →[G] B where
  toFun z := wedgeProjFun S B z.1 z.2
  map_smul' g z := by
    obtain ⟨s, z⟩ := z
    obtain ⟨a, b, rfl⟩ := smk_surjective z
    obtain t | _ := (show S ⊕ Unit from a)
    · change (if g • s = g • t then g • b else B.pt) = g • (if s = t then b else B.pt)
      by_cases h : s = t
      · rw [ite_eq_left h, ite_eq_left (congrArg _ h)]
      · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (smul_left_cancel g h'), B.smul_pt]
    · exact (B.smul_pt g).symm

omit [Finite S] in
theorem continuous_wedgeProj : Continuous (wedgeProj (G := G) S B) :=
  continuous_prod_of_discrete_left.2 fun s ↦ (wedgeProjFun S B s).continuous

variable {B} [Finite G] [ContinuousConstSMul G S]

/-- The transfer of the class on `S × (S₊ ∧ B)` which is given by the components, for
`w ∈ K̃_G(B)`, is the pullback of `w` along `S₊ ∧ B → B`. -/
theorem pushK_wedgeProj (hB : IsCompactT2 B) (y : reducedContinuousK B) :
    pushK ((withBasepoint G S).smash B) S
        (pullContinuousK (wedgeProj S B) (continuous_wedgeProj S B) y.1) =
      pullContinuousK (underlyingHom (wedgeFold S B)) (continuous_underlyingHom _) y.1 := by
  have hS : IsCompactT2 (withBasepoint G S) := isCompactT2_withBasepoint G S
  let U := (withBasepoint G S).smash B
  let z := pushK U S (pullContinuousK (wedgeProj S B) (continuous_wedgeProj S B) y.1)
  have hz : pullContinuousK (baseMap U) continuous_const z = 0 := by
    let c : S × PUnit.{1} →[G] B := ⟨fun _ ↦ B.pt, fun g _ ↦ (B.smul_pt g).symm⟩
    refine (pull_pushK (f := baseMap U) (hf := continuous_const) (ψ := wedgeProj S B)
      (hψ := continuous_wedgeProj S B) (ψ' := c) (hψ' := continuous_const) (fun _ _ ↦ rfl)
      y.1).trans ?_
    rw [pull_reduced_eq_zero y c continuous_const fun _ ↦ rfl, map_zero]
  let z' : reducedContinuousK U := ⟨z, hz⟩
  suffices h : z' = reducedKMap (wedgeFold S B) y from congrArg Subtype.val h
  refine pull_smashQuot_injective hS hB ?_
  let i : S × B →[G] withBasepoint G S × B :=
    ⟨fun p ↦ (basepointIncl G S p.1, p.2), fun _ _ ↦ rfl⟩
  let j : PUnit.{1} × B →[G] withBasepoint G S × B :=
    ⟨fun p ↦ (baseMap (withBasepoint G S) p.1, p.2), fun _ _ ↦ rfl⟩
  have hd := isClopenDecomposition_withBasepoint G S
  have hij : IsClopenDecomposition i j := by
    refine ⟨hd.left.prodMap .id, hd.right.prodMap .id, ?_⟩
    have h1 : Set.range i = Prod.fst ⁻¹' Set.range (basepointIncl G S) := Set.ext fun p ↦
      ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, congrArg Prod.fst hq⟩, fun ⟨s, hs⟩ ↦ ⟨(s, p.2), Prod.ext hs rfl⟩⟩
    have h2 : Set.range j = Prod.fst ⁻¹' Set.range (baseMap (withBasepoint G S)) :=
      Set.ext fun p ↦ ⟨fun ⟨q, hq⟩ ↦ ⟨q.1, congrArg Prod.fst hq⟩,
        fun ⟨s, hs⟩ ↦ ⟨(s, p.2), Prod.ext hs rfl⟩⟩
    rw [h1, h2, ← hd.isCompl.compl_eq, Set.preimage_compl]
    exact isCompl_compl
  let q := smashQuot (withBasepoint G S) B
  have hq := continuous_smashQuot (withBasepoint G S) B
  refine eq_of_pull_eq hij ?_ ?_
  · let k : S × B →[G] U := q.comp i
    have hk : Continuous k := hq.comp hij.left.continuous
    let a : S × B →[G] S := ⟨Prod.fst, fun _ _ ↦ rfl⟩
    let ψ : S × (S × B) →[G] B := (wedgeProj S B).comp ⟨fun p ↦ (p.1, k p.2), fun g p ↦
      Prod.ext rfl (k.map_smul g p.2)⟩
    have hψ : Continuous ψ := (continuous_wedgeProj S B).comp
      (continuous_fst.prodMk (hk.comp continuous_snd))
    let π : S × B →[G] B := ⟨Prod.snd, fun _ _ ↦ rfl⟩
    refine (pull_pull (k := k) (hk := hk) (fun _ ↦ rfl) z).trans ?_
    refine (pull_pushK (ψ' := ψ) (hψ' := hψ) (fun _ _ ↦ rfl) y.1).trans ?_
    refine (pushK_of_graph a continuous_fst _ ?_).trans ?_
    · refine (pull_pull (k := ψ.comp (graphComplIncl a))
        (hk := hψ.comp (continuous_graphComplIncl a)) (fun _ ↦ rfl) y.1).trans ?_
      exact pull_reduced_eq_zero y _ _ fun p ↦ ite_eq_right p.2
    · refine (pull_pull (k := π) (hk := continuous_snd) (fun p ↦ ite_eq_left rfl) y.1).trans ?_
      refine Eq.symm ((pull_pull (k := k) (hk := hk) (fun _ ↦ rfl) _).trans ?_)
      exact pull_pull (k := π) (hk := continuous_snd) (fun p ↦ rfl) y.1
  · let k : PUnit.{1} × B →[G] U := q.comp j
    have hk : Continuous k := hq.comp hij.right.continuous
    let c : S × (PUnit.{1} × B) →[G] B := ⟨fun _ ↦ B.pt, fun g _ ↦ (B.smul_pt g).symm⟩
    refine (pull_pull (k := k) (hk := hk) (fun _ ↦ rfl) z).trans ?_
    refine (pull_pushK (ψ' := c) (hψ' := continuous_const) (fun _ _ ↦ rfl) y.1).trans ?_
    rw [pull_reduced_eq_zero y c continuous_const fun _ ↦ rfl, map_zero]
    refine Eq.symm ((pull_pull (k := k) (hk := hk) (fun _ ↦ rfl) _).trans ?_)
    let c' : PUnit.{1} × B →[G] B := ⟨fun _ ↦ B.pt, fun g _ ↦ (B.smul_pt g).symm⟩
    refine (pull_pull (k := c') (hk := continuous_const) (fun _ ↦ rfl) y.1).trans ?_
    exact pull_reduced_eq_zero y c' continuous_const fun _ ↦ rfl

end Wedge

section Disjoint

variable [Finite G] [ContinuousConstSMul G S] {B : PointedGSpace.{w} G} (hB : IsCompactT2 B)
  {ψ : S × P →[G] B} (hψ : Continuous ψ) {φ : P →[G] B} (hφ : Continuous φ)
  (h : ∀ p, (∃ s, φ p = ψ (s, p) ∧ ∀ t, t ≠ s → ψ (t, p) = B.pt) ∨
    φ p = B.pt ∧ ∀ t, ψ (t, p) = B.pt)

include hB hψ in
omit [DiscreteTopology S] [Finite G] [ContinuousConstSMul G S] in
/-- A family of maps `ψ_s : P → B` with disjoint supports factors over the space `S₊ ∧ B`. -/
theorem exists_wedge_lift (h : ∀ p, (∃ s, ∀ t, t ≠ s → ψ (t, p) = B.pt) ∨
    ∀ t, ψ (t, p) = B.pt) : ∃ k : P →[G] (withBasepoint G S).smash B, Continuous k ∧
      (∀ s p, (∀ t, t ≠ s → ψ (t, p) = B.pt) → k p = smk (basepointIncl G S s) (ψ (s, p))) ∧
        ∀ p, (∀ t, ψ (t, p) = B.pt) → k p = ((withBasepoint G S).smash B).pt := by
  have := hB.t2Space
  let U := (withBasepoint G S).smash B
  let F : P → U := fun p ↦ if h : ∃ s, ψ (s, p) ≠ B.pt then
    smk (basepointIncl G S h.choose) (ψ (h.choose, p)) else U.pt
  have h0 : ∀ p, (∀ t, ψ (t, p) = B.pt) → F p = U.pt := fun p hp ↦
    dite_eq_right fun ⟨s, hs⟩ ↦ hs (hp s)
  have h1 : ∀ s p, (∀ t, t ≠ s → ψ (t, p) = B.pt) →
      F p = smk (basepointIncl G S s) (ψ (s, p)) := by
    intro s p hp
    by_cases hs : ψ (s, p) = B.pt
    · rw [h0 p fun t ↦ if e : t = s then e ▸ hs else hp t e, hs]
      exact (Smash.mk_right _).symm
    · have h2 : ∃ s, ψ (s, p) ≠ B.pt := ⟨s, hs⟩
      have h3 : h2.choose = s := by_contra fun e ↦ h2.choose_spec (hp _ e)
      exact (dite_eq_left h2).trans (by rw [h3])
  refine ⟨⟨F, fun g p ↦ ?_⟩, ?_, h1, h0⟩
  · have hg : ∀ t, ψ (t, g • p) = g • ψ (g⁻¹ • t, p) := fun t ↦ by
      rw [← map_smul, Prod.smul_mk, smul_inv_smul]
    obtain ⟨s, hs⟩ | hs := h p
    · refine (h1 (g • s) (g • p) fun t ht ↦ ?_).trans ?_
      · rw [hg, hs _ fun e ↦ ht (inv_smul_eq_iff.1 e), B.smul_pt]
      · rw [h1 s p hs, hg, inv_smul_smul]
        rfl
    · rw [h0 (g • p) fun t ↦ by rw [hg, hs, B.smul_pt], h0 p hs]
      exact (U.smul_pt g).symm
  · let C : Option S → Set P := fun o ↦ o.elim {p | ∀ t, ψ (t, p) = B.pt}
      fun s ↦ {p | ∀ t, t ≠ s → ψ (t, p) = B.pt}
    have hc : ∀ t, IsClosed {p | ψ (t, p) = B.pt} := fun t ↦
      isClosed_eq (hψ.comp (Continuous.prodMk_right t)) continuous_const
    refine (locallyFinite_of_finite C).continuous (eq_univ_of_forall fun p ↦ ?_) ?_ ?_
    · obtain ⟨s, hs⟩ | hs := h p
      · exact mem_iUnion.2 ⟨some s, hs⟩
      · exact mem_iUnion.2 ⟨none, hs⟩
    · rintro (_ | s)
      · have h2 : C none = ⋂ t, {p | ψ (t, p) = B.pt} := by
          ext p
          simp only [mem_iInter]
          rfl
        rw [h2]
        exact isClosed_iInter hc
      · have h2 : C (some s) = ⋂ t, ⋂ (_ : t ≠ s), {p | ψ (t, p) = B.pt} := by
          ext p
          simp only [mem_iInter]
          rfl
        rw [h2]
        exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ hc t
    · rintro (_ | s)
      · exact (continuousOn_const (c := U.pt)).congr fun p hp ↦ h0 p hp
      · refine ContinuousOn.congr (f := fun p ↦ smk (basepointIncl G S s) (ψ (s, p))) ?_
          fun p hp ↦ h1 s p hp
        exact (Collapse.continuous_mk.comp (continuous_const.prodMk
          (hψ.comp (Continuous.prodMk_right s)))).continuousOn

include hB h in
/-- **The transfer for a family of maps with disjoint supports.** Let `B` be a pointed compact
Hausdorff `G`-space and `ψ : S × P → B`, `φ : P → B` equivariant maps such that for each `p ∈ P` all
points `ψ(s, p)` except for `φ(p)`, for one `s`, are the base point. Then the transfer of `ψ^* w` is
`φ^* w` for each `w ∈ K̃_G(B)`. -/
theorem pushK_of_disjoint (y : reducedContinuousK B) :
    pushK P S (pullContinuousK ψ hψ y.1) = pullContinuousK φ hφ y.1 := by
  obtain ⟨k, hk, h1, h2⟩ := exists_wedge_lift hB hψ fun p ↦
    (h p).imp (fun ⟨s, hs⟩ ↦ ⟨s, hs.2⟩) fun hs ↦ hs.2
  have h3 : ∀ s p, wedgeProj S B (s, k p) = ψ (s, p) := fun s p ↦ by
    obtain ⟨t, -, ht⟩ | ⟨-, ht⟩ := h p
    · rw [h1 t p ht]
      by_cases e : s = t
      · exact (ite_eq_left e).trans (by rw [e])
      · exact (ite_eq_right e).trans (ht s e).symm
    · rw [h2 p ht]
      exact (ht s).symm
  have h4 : ∀ p, underlyingHom (wedgeFold S B) (k p) = φ p := fun p ↦ by
    obtain ⟨t, hφ, ht⟩ | ⟨hφ, ht⟩ := h p
    · rw [h1 t p ht]
      exact hφ.symm
    · rw [h2 p ht]
      exact hφ.symm
  refine (pull_pushK (f := k) (hf := hk) (ψ := wedgeProj S B) (hψ := continuous_wedgeProj S B) h3
    y.1).symm.trans ?_
  exact (congrArg _ (pushK_wedgeProj S hB y)).trans (pull_pull h4 y.1)

end Disjoint

end TopComb.BurnsideRing
