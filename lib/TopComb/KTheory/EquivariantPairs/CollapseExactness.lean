module

public import TopComb.EquivariantHomotopy.StableTheory.SpherePinch
public import TopComb.KTheory.EquivariantPairs.ZeroSets

/-!
# Exactness of equivariant K-theory for closed pairs

Let `G` be a finite group, `X` a normal `G`-space, `A ⊆ X` a closed `G`-subspace and `q : X → Y` an
equivariant quotient map which collapses `A` to a point `y₀`. The sequence
`K̃_G(Y) → K_G(X) → K_G(A)` is exact: an element of `K_G(X)` which restricts to zero on `A` is the
image of an element of `K_G(Y)` which restricts to zero at `y₀`
(`TopComb.BurnsideRing.exists_pull_collapse_eq`).

Let `E` be a bundle on `X` with morphisms `φ : E → V` and `ψ : V → E` to a product bundle which are
inverse to each other on `A`, and let `d = 1 - ψφ`. The morphisms `(d, φ(1 + d)) : E → E ⊕ V` and
`(d, ψ) : E ⊕ V → E` have the composite `d² + (1 - d)(1 + d) = 1`, and the idempotent of `E ⊕ V`
which they define is the projection onto `V` on `A`. It is therefore an idempotent of a product
bundle which is constant on `A`, and it defines a bundle on `Y`.

Compare G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), Proposition (2.6).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology
open scoped Classical

namespace TopComb.BurnsideRing

universe u v w v'

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {Y : Type w} [TopologicalSpace Y] [MulAction G Y]

open ContinuousBundle

/-! ### Morphisms on quotient spaces -/

section Quotient

variable {q : X →[G] Y} (hq : IsQuotientMap q)

include hq in
/-- A morphism of product bundles which is constant on the fibres of an equivariant quotient map is
induced from a morphism on the quotient space. -/
theorem exists_pull_map_eq_of_quotient {V W : FDRep ℂ G}
    (u : (trivial G X).obj V ⟶ (trivial G X).obj W)
    (hu : ∀ x x', q x = q x' → ambientFun u x = ambientFun u x') :
    ∃ v : (trivial G Y).obj V ⟶ (trivial G Y).obj W, (pull q hq.continuous).map v = u := by
  let m : Y → (V.V ⟶ W.V) := fun y ↦ ambientFun u (hq.surjective y).choose
  have hm (x : X) : m (q x) = ambientFun u x := hu _ _ (hq.surjective (q x)).choose_spec
  have hG (g : G) (y : Y) : actionHom V g ≫ m (g • y) = m y ≫ actionHom W g := by
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [← map_smul, hm, hm]
    exact ambientFun_naturality u g x
  have hc : MatrixContinuous m := fun l ↦ hq.continuous_iff.2 <|
    (matrixContinuous_ambientFun u l).congr fun x ↦ congrArg l (hm x).symm
  refine ⟨liftHom _ _ (homOfFun m hG) hc, hom_ext_onFibre fun x ↦ ?_⟩
  have h : ambientHom u = u.val := (Category.id_comp _).trans (Category.comp_id _)
  change 𝟙 V.V ≫ m (q x) ≫ 𝟙 W.V = _
  rw [Category.id_comp, Category.comp_id, hm]
  exact congrArg (fun k ↦ NatTrans.app k (ActionCategory.objEquiv G X x)) h

include hq in
/-- The pullback along an equivariant quotient map is faithful. -/
theorem pull_map_injective {E F : ContinuousBundle G Y} {u v : E ⟶ F}
    (h : (pull q hq.continuous).map u = (pull q hq.continuous).map v) : u = v := by
  refine hom_ext_onFibre fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hq.surjective y
  exact congrArg (fun u ↦ onFibre u x) h

end Quotient

/-! ### Exactness -/

section Exactness

/-- The matrix entries of a morphism of product bundles are its values. -/
theorem ambientFun_trivial {V W : FDRep ℂ G} (u : (trivial G X).obj V ⟶ (trivial G X).obj W)
    (x : X) : ambientFun u x = onFibre u x := by
  have h : ambientHom u = u.val := (Category.id_comp _).trans (Category.comp_id _)
  exact congrArg (fun k ↦ NatTrans.app k (ActionCategory.objEquiv G X x)) h

variable [Finite G] [ContinuousConstSMul G X] [NormalSpace X] {A : Type v'} [TopologicalSpace A]
  [MulAction G A] [Nonempty A] {i : A →[G] X} (hi : IsClosedEmbedding i) {q : X →[G] Y} {y₀ : Y}
  (hq : IsCollapse q (Set.range i) y₀)

include hq in
/-- A bundle on `X` which is trivial on the closed subspace `A` is the pullback of a bundle `B` on
`X/A`. The fibre of `B` at the base point is the given representation. -/
theorem exists_bundle_of_collapse (E : ContinuousBundle G X) (V : FDRep ℂ G)
    (e : (pull i hi.continuous).obj E ≅ (trivial G A).obj V) :
    ∃ B : ContinuousBundle G Y, Nonempty ((pull q hq.isQuotientMap.continuous).obj B ≅ E) ∧
      ∀ {Z : Type*} [TopologicalSpace Z] [MulAction G Z] (b : Z →[G] Y) (hb : Continuous b),
        (∀ z, b z = y₀) → Nonempty ((pull b hb).obj B ≅ (trivial G Z).obj V) := by
  obtain ⟨φ, hφ⟩ := exists_pull_map_eq hi (F := (trivial G X).obj V) e.hom
  obtain ⟨ψ, hψ⟩ := exists_pull_map_eq hi (E := (trivial G X).obj V) e.inv
  let d : E ⟶ E := 𝟙 E - φ ≫ ψ
  have hd (a : A) : onFibre d (i a) = 0 := by
    have h1 := congrArg (fun m ↦ onFibre m a) (e.hom_inv_id)
    rw [← hφ, ← hψ] at h1
    change onFibre φ (i a) ≫ onFibre ψ (i a) = 𝟙 _ at h1
    rw [onFibre_sub, onFibre_comp, onFibre_id, h1, sub_self]
  have he (a : A) : onFibre ψ (i a) ≫ onFibre φ (i a) = 𝟙 V.V := by
    have h1 := congrArg (fun m ↦ onFibre m a) (e.inv_hom_id)
    rwa [← hφ, ← hψ] at h1
  -- the retraction of `E` onto the direct sum of two product bundles
  let U := E.ambient ⊞ V
  let T := trivial G X
  let j : E ⟶ T.obj U := d ≫ E.inclusion ≫ T.map biprod.inl + (𝟙 E + d) ≫ φ ≫ T.map biprod.inr
  let k : T.obj U ⟶ E := T.map biprod.fst ≫ E.projection ≫ d + T.map biprod.snd ≫ ψ
  have h11 : T.map (biprod.inl : E.ambient ⟶ U) ≫ T.map biprod.fst = 𝟙 _ := by
    rw [← T.map_comp, biprod.inl_fst, T.map_id]
  have h12 : T.map (biprod.inl : E.ambient ⟶ U) ≫ T.map biprod.snd = 0 := by
    rw [← T.map_comp, biprod.inl_snd, T.map_zero]
  have h21 : T.map (biprod.inr : V ⟶ U) ≫ T.map biprod.fst = 0 := by
    rw [← T.map_comp, biprod.inr_fst, T.map_zero]
  have h22 : T.map (biprod.inr : V ⟶ U) ≫ T.map biprod.snd = 𝟙 _ := by
    rw [← T.map_comp, biprod.inr_snd, T.map_id]
  have hjk : j ≫ k = 𝟙 E := by
    have h1 : j ≫ k = d ≫ (E.inclusion ≫ E.projection) ≫ d + (𝟙 E + d) ≫ φ ≫ ψ := by
      simp only [j, k, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% h11,
        reassoc_of% h12, reassoc_of% h21, reassoc_of% h22, zero_comp, comp_zero, add_zero, zero_add]
    have h2 : φ ≫ ψ = 𝟙 E - d := (sub_sub_cancel _ _).symm
    rw [h1, E.inclusion_projection, Category.id_comp, h2]
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
    abel
  let N : T.obj U ⟶ T.obj U := k ≫ j
  have hN : N ≫ N = N := by
    change (k ≫ j) ≫ k ≫ j = _
    rw [Category.assoc, reassoc_of% hjk]
  -- on `A` the idempotent is the projection onto `V`
  have hc (a : A) : onFibre N (i a) = onFibre (T.map (biprod.snd ≫ biprod.inr : U ⟶ U)) (i a) := by
    have h1 : onFibre j (i a) = onFibre φ (i a) ≫ onFibre (T.map biprod.inr) (i a) := by
      change onFibre d (i a) ≫ _ + (𝟙 _ + onFibre d (i a)) ≫ _ = _
      rw [hd, zero_comp, zero_add, add_zero, Category.id_comp]
      rfl
    have h2 : onFibre k (i a) = onFibre (T.map biprod.snd) (i a) ≫ onFibre ψ (i a) := by
      change _ ≫ _ ≫ onFibre d (i a) + _ = _
      rw [hd, comp_zero, comp_zero, zero_add]
      rfl
    change onFibre k (i a) ≫ onFibre j (i a) = _
    rw [h1, h2, Category.assoc, reassoc_of% he a]
    rfl
  obtain ⟨M, hM⟩ := exists_pull_map_eq_of_quotient hq.isQuotientMap N fun x x' h ↦ by
    rcases hq.eq_of_map_eq x x' h with rfl | ⟨⟨a, rfl⟩, a', rfl⟩
    · rfl
    · rw [ambientFun_trivial, ambientFun_trivial]
      exact (hc a).trans (hc a').symm
  have hM' : M ≫ M = M := pull_map_injective hq.isQuotientMap <|
    ((pull q hq.isQuotientMap.continuous).map_comp M M).trans
      ((congrArg₂ (fun m n : T.obj U ⟶ T.obj U ↦ m ≫ n) hM hM).trans (hN.trans hM.symm))
  obtain ⟨B, a, b, hab, hba⟩ := IsIdempotentComplete.idempotents_split _ M hM'
  refine ⟨B, ?_, fun {Z} _ _ b' hb' hz ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := map_splitting (pull q hq.isQuotientMap.continuous) hab hba
    exact ⟨splittingIso h1 (h2.trans hM) hjk rfl⟩
  · obtain ⟨h1, h2⟩ := map_splitting (pull b' hb') hab hba
    let a₀ : A := Classical.arbitrary A
    have h3 : (pull b' hb').map M = (trivial G Z).map (biprod.snd ≫ biprod.inr : U ⟶ U) := by
      refine hom_ext_onFibre fun z ↦ ?_
      change onFibre M (b' z) = onFibre (T.map (biprod.snd ≫ biprod.inr : U ⟶ U)) (i a₀)
      rw [hz, ← hq.map_eq _ ⟨a₀, rfl⟩]
      exact (congrArg (fun m ↦ onFibre m (i a₀)) hM).trans (hc a₀)
    exact ⟨splittingIso h1 (h2.trans h3) (a' := (trivial G Z).map biprod.inr)
      (b' := (trivial G Z).map biprod.snd)
      (((trivial G Z).map_comp _ _).symm.trans ((congrArg (trivial G Z).map biprod.inr_snd).trans
        ((trivial G Z).map_id V))) ((trivial G Z).map_comp _ _).symm⟩

include hi hq in
/-- **Exactness of `K̃_G(X/A) → K_G(X) → K_G(A)`.** Let `q : X → Y` collapse the nonempty closed
`G`-subspace `A` of the normal space `X` to the point `y₀`. An element of `K_G(X)` which restricts
to zero on `A` is the image of an element of `K_G(Y)` which restricts to zero at `y₀`. -/
theorem exists_pull_collapse_eq {x : ContinuousK G X} (hx : pullContinuousK i hi.continuous x = 0) :
    ∃ y : ContinuousK G Y, pullContinuousK q hq.isQuotientMap.continuous y = x ∧
      ∀ {Z : Type*} [TopologicalSpace Z] [MulAction G Z] (b : Z →[G] Y) (hb : Continuous b),
        (∀ z, b z = y₀) → pullContinuousK b hb y = 0 := by
  obtain ⟨E, V, rfl⟩ := continuousK_exists_bundle_sub_product x
  rw [productBundleK_of, map_sub, sub_eq_zero] at hx
  obtain ⟨W, ⟨u⟩⟩ := exists_iso_pull_add i hi.continuous E ((trivial G X).obj V) hx
  have := preservesBinaryBiproducts_of_preservesBiproducts (pull i hi.continuous)
  have := preservesBinaryBiproducts_of_preservesBiproducts (trivial G A)
  let e : (pull i hi.continuous).obj (E ⊞ (trivial G X).obj W) ≅ (trivial G A).obj (V ⊞ W) :=
    (pull i hi.continuous).mapBiprod _ _ ≪≫ (show _ ≅ (trivial G A).obj V ⊞ (trivial G A).obj W
      from u) ≪≫ ((trivial G A).mapBiprod V W).symm
  obtain ⟨B, ⟨h1⟩, h2⟩ := exists_bundle_of_collapse hi hq _ _ e
  refine ⟨SplitK0.of B - productBundleK G Y (SplitK0.of (V ⊞ W)), ?_, fun b hb hz ↦ ?_⟩
  · rw [map_sub, pullContinuousK_of, pullContinuousK_productBundleK, SplitK0.of_congr h1,
      SplitK0.of_biprod, SplitK0.of_biprod, map_add, productBundleK_of G X W]
    abel
  · obtain ⟨h3⟩ := h2 b hb hz
    rw [map_sub, pullContinuousK_of, pullContinuousK_productBundleK, SplitK0.of_congr h3,
      productBundleK_of, sub_self]

end Exactness

end TopComb.BurnsideRing
