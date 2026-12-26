module

public import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
public import TopComb.CohenMacaulay.Join
public import TopComb.PosetProducts.FaceComplex

/-!
# The chain complex of a join

Let `S` and `T` be sets of faces on two sets of vertices that are placed one after the other in an
ordered set. The faces of the join are the unions `s ∪ t` with `s ∈ S` and `t ∈ T`. The chain
complex of the join, graded by the number of vertices, is the tensor product of the chain complexes
of `S` and `T`: the face `s ∪ t` corresponds to `s ⊗ t`.

* `TopComb.PosetProducts.joinIso`: the isomorphism of chain complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory HomologicalComplex Finsupp
open scoped TensorProduct

universe u

namespace TopComb.PosetProducts

open SetChain

variable {α β γ : Type u} [LinearOrder α] [LinearOrder β] [LinearOrder γ] {i : α ↪o γ} {j : β ↪o γ}
  (R : Type u) [CommRing R] {S : Set (Finset α)} {T : Set (Finset β)} {U : Set (Finset γ)}

/-- The join of chains, for given numbers of vertices. -/
def faceJoin (hij : ∀ a b, i a < j b)
    (hU : ∀ s ∈ S, ∀ t ∈ T, s.map i.toEmbedding ∪ t.map j.toEmbedding ∈ U) {p q n : ℕ}
    (h : p + q = n) : faceChains R S p →ₗ[R] faceChains R T q →ₗ[R] faceChains R U n :=
  LinearMap.mk₂ R
    (fun x y => ⟨chainJoin R i j x y, supp_chainJoin hij hU h x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _)) fun _ _ _ => Subtype.ext (map_smul _ _ _)

variable (hij : ∀ a b, i a < j b)
  (hU : ∀ s ∈ S, ∀ t ∈ T, s.map i.toEmbedding ∪ t.map j.toEmbedding ∈ U)

@[simp]
theorem coe_faceJoin {p q n : ℕ} (h : p + q = n) (x : faceChains R S p) (y : faceChains R T q) :
    (faceJoin R hij hU h x y : Finset γ →₀ R) = chainJoin R i j x y := rfl

/-- The union of two faces. -/
def unionFace {p q n : ℕ} (h : p + q = n) (s : faces S p) (t : faces T q) : faces U n :=
  ⟨s.1.map i.toEmbedding ∪ t.1.map j.toEmbedding, hU _ s.2.1 _ t.2.1, by
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, s.2.2, t.2.2, h]
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hv'
    exact (hij a b).ne hb.symm⟩

theorem faceJoin_faceChain {p q n : ℕ} (h : p + q = n) (s : faces S p) (t : faces T q) :
    faceJoin R hij hU h (faceChain R s) (faceChain R t) = faceChain R (unionFace hij hU h s t) := by
  refine Subtype.ext ?_
  rw [coe_faceJoin]
  change chainJoin R i j (single s.1 1) (single t.1 1) = _
  rw [chainJoin_single_single, mul_one]
  rfl

/-- The boundary of a join. -/
theorem faceBoundary_faceJoin_succ_succ (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (hT : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T) (hU' : ∀ s ∈ U, ∀ t ⊆ s, t ∈ U) {p q n : ℕ}
    (h : p + 1 + (q + 1) = n + 1) (x : faceChains R S (p + 1)) (y : faceChains R T (q + 1)) :
    faceBoundary R hU' n (faceJoin R hij hU h x y) =
      faceJoin R hij hU (by omega) (faceBoundary R hS p x) y +
        (-1 : ℤ) ^ (p + 1) • faceJoin R hij hU (by omega) x (faceBoundary R hT q y) := by
  rw [show ∀ z : faceChains R U n, (-1 : ℤ) ^ (p + 1) • z = (-1 : R) ^ (p + 1) • z from fun z => by
    have h' := Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (p + 1)) z
    push_cast at h'
    exact h'.symm]
  exact Subtype.ext (bd_chainJoin hij (fun s hs => ((supp_iff R).1 x.2 s hs).2) y.1)

theorem bd_eq_zero_of_zero (x : faceChains R S 0) : bd R x.1 = 0 := by
  rw [← Finsupp.sum_single x.1, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  have h : s = ∅ :=
    Finset.card_eq_zero.1 ((supp_iff R).1 x.2 s (Finsupp.mem_support_iff.1 hs)).2
  subst h
  simp [bd_single, bdFace]

theorem faceBoundary_faceJoin_zero_succ
    (hT : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T) (hU' : ∀ s ∈ U, ∀ t ⊆ s, t ∈ U) {q n : ℕ}
    (h : 0 + (q + 1) = n + 1) (x : faceChains R S 0) (y : faceChains R T (q + 1)) :
    faceBoundary R hU' n (faceJoin R hij hU h x y) =
      faceJoin R hij hU (by omega) x (faceBoundary R hT q y) := by
  refine Subtype.ext ((bd_chainJoin hij (fun s hs => ((supp_iff R).1 x.2 s hs).2) y.1).trans ?_)
  rw [bd_eq_zero_of_zero, map_zero, LinearMap.zero_apply, zero_add, pow_zero, one_smul]
  rfl

theorem faceBoundary_faceJoin_succ_zero (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S)
    (hU' : ∀ s ∈ U, ∀ t ⊆ s, t ∈ U) {p n : ℕ}
    (h : p + 1 + 0 = n + 1) (x : faceChains R S (p + 1)) (y : faceChains R T 0) :
    faceBoundary R hU' n (faceJoin R hij hU h x y) =
      faceJoin R hij hU (by omega) (faceBoundary R hS p x) y := by
  refine Subtype.ext ((bd_chainJoin hij (fun s hs => ((supp_iff R).1 x.2 s hs).2) y.1).trans ?_)
  rw [bd_eq_zero_of_zero, map_zero, smul_zero, add_zero]
  rfl

variable (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hT : ∀ s ∈ T, ∀ t ⊆ s, t ∈ T)
  (hU' : ∀ s ∈ U, ∀ t ⊆ s, t ∈ U)

/-- The join of chains, as a morphism between the terms of the chain complexes. -/
def joinHomXX {p q n : ℕ} (h : p + q = n) :
    (faceComplex R hS).X p ⊗ (faceComplex R hT).X q ⟶ (faceComplex R hU').X n :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun x y => faceJoin R hij hU h x y)
    (fun _ _ _ => LinearMap.map_add₂ (faceJoin R hij hU h) _ _ _)
    (fun _ _ _ => LinearMap.map_smul₂ (faceJoin R hij hU h) _ _ _)
    (fun x _ _ => map_add (faceJoin R hij hU h x) _ _)
    (fun _ x _ => map_smul (faceJoin R hij hU h x) _ _)

/-- The join of chains in degree `n` of the tensor product of the chain complexes. -/
def joinHomX (n : ℕ) :
    (HomologicalComplex.tensorObj (faceComplex R hS) (faceComplex R hT)).X n ⟶
      (faceComplex R hU').X n :=
  mapBifunctorDesc fun _ _ h => joinHomXX R hij hU hS hT hU' h

@[reassoc (attr := simp)]
theorem ι_joinHomX (p q n : ℕ) (h : p + q = n) :
    ιTensorObj (faceComplex R hS) (faceComplex R hT) p q n h ≫ joinHomX R hij hU hS hT hU' n =
      joinHomXX R hij hU hS hT hU' h :=
  ι_mapBifunctorDesc _ _ _ _

/-- The join of chains is a map of chain complexes from the tensor product. -/
def joinHom : HomologicalComplex.tensorObj (faceComplex R hS) (faceComplex R hT) ⟶
    faceComplex R hU' where
  f n := joinHomX R hij hU hS hT hU' n
  comm' m n hmn := by
    obtain rfl : n + 1 = m := hmn
    refine mapBifunctor.hom_ext fun p q h => ?_
    rw [mapBifunctor.d_eq]
    change ιTensorObj _ _ p q (n + 1) h ≫ _ = ιTensorObj _ _ p q (n + 1) h ≫ _
    rw [ι_joinHomX_assoc, Preadditive.add_comp, Preadditive.comp_add]
    rcases p with _ | p <;> rcases q with _ | q
    · simp at h
    · obtain rfl : q = n := by simpa using h
      rw [ChainComplex.ιTensorObj_D₁_zero_assoc, ChainComplex.ιTensorObj_D₂_succ_assoc,
        Limits.zero_comp, zero_add, pow_zero, one_smul, Category.assoc, ι_joinHomX,
        faceComplex_d R hU', faceComplex_d R hT]
      refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
      exact faceBoundary_faceJoin_zero_succ R hij hU hT hU' h x y
    · obtain rfl : p = n := by simpa using h
      rw [ChainComplex.ιTensorObj_D₁_succ_assoc, ChainComplex.ιTensorObj_D₂_zero_assoc,
        Limits.zero_comp, add_zero, ι_joinHomX, faceComplex_d R hU',
        faceComplex_d R hS]
      refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
      exact faceBoundary_faceJoin_succ_zero R hij hU hS hU' h x y
    · rw [ChainComplex.ιTensorObj_D₁_succ_assoc, ChainComplex.ιTensorObj_D₂_succ_assoc,
        Preadditive.zsmul_comp, Category.assoc, ι_joinHomX, ι_joinHomX,
        faceComplex_d R hU', faceComplex_d R hS, faceComplex_d R hT]
      refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
      exact faceBoundary_faceJoin_succ_succ R hij hU hS hT hU' h x y

/-! ### The inverse map -/

/-- The tensor `s ⊗ t` in the tensor product of the chain complexes. -/
def tensorFace {p q n : ℕ} (h : p + q = n) (s : faces S p) (t : faces T q) :
    (HomologicalComplex.tensorObj (faceComplex R hS) (faceComplex R hT)).X n :=
  ιTensorObj (faceComplex R hS) (faceComplex R hT) p q n h
    ((show (faceComplex R hS).X p from faceChain R s) ⊗ₜ[R]
      (show (faceComplex R hT).X q from faceChain R t))

theorem joinHomX_tensorFace {p q n : ℕ} (h : p + q = n) (s : faces S p) (t : faces T q) :
    joinHomX R hij hU hS hT hU' n (tensorFace R hS hT h s t) =
      faceChain R (unionFace hij hU h s t) := by
  have h₁ := congrArg (fun f => f ((show (faceComplex R hS).X p from faceChain R s) ⊗ₜ[R]
      (show (faceComplex R hT).X q from faceChain R t)))
    (ι_joinHomX R hij hU hS hT hU' p q n h)
  exact h₁.trans (faceJoin_faceChain R hij hU h s t)

/-- A morphism from the tensor product is determined by its values on the tensors `s ⊗ t`. -/
theorem tensorFace_hom_ext {n : ℕ} {M : ModuleCat.{u} R}
    {f g : (HomologicalComplex.tensorObj (faceComplex R hS) (faceComplex R hT)).X n ⟶ M}
    (hfg : ∀ (p q : ℕ) (h : p + q = n) (s : faces S p) (t : faces T q),
      f (tensorFace R hS hT h s t) = g (tensorFace R hS hT h s t)) : f = g := by
  refine mapBifunctor.hom_ext fun p q h => ModuleCat.hom_ext (TensorProduct.ext ?_)
  exact faceChains_hom_ext R fun s => faceChains_hom_ext R fun t => hfg p q h s t

variable (hU'' : ∀ u ∈ U, ∃ s ∈ S, ∃ t ∈ T, s.map i.toEmbedding ∪ t.map j.toEmbedding = u)

include hij hU in
theorem card_choose_add_card_choose {n : ℕ} (u : faces U n) :
    (hU'' u.1 u.2.1).choose.card + (hU'' u.1 u.2.1).choose_spec.2.choose.card = n := by
  have h := (hU'' u.1 u.2.1).choose_spec.2.choose_spec
  have h' := (unionFace hij hU rfl ⟨_, (hU'' u.1 u.2.1).choose_spec.1, rfl⟩ ⟨_, h.1, rfl⟩).2.2
  exact h'.symm.trans ((congrArg Finset.card h.2).trans u.2.2)

/-- The tensor `s ⊗ t` for a face `s ∪ t` of the join. -/
def unionTensor {n : ℕ} (u : faces U n) :
    (HomologicalComplex.tensorObj (faceComplex R hS) (faceComplex R hT)).X n :=
  tensorFace R hS hT (p := (hU'' u.1 u.2.1).choose.card)
    (q := (hU'' u.1 u.2.1).choose_spec.2.choose.card) (n := n)
    (card_choose_add_card_choose hij hU hU'' u)
    ⟨_, (hU'' u.1 u.2.1).choose_spec.1, rfl⟩ ⟨_, (hU'' u.1 u.2.1).choose_spec.2.choose_spec.1, rfl⟩

/-- The inverse of the join of chains, which maps `s ∪ t` to `s ⊗ t`. -/
def joinInvX (n : ℕ) : (faceComplex R hU').X n ⟶
    (HomologicalComplex.tensorObj (faceComplex R hS) (faceComplex R hT)).X n :=
  ModuleCat.ofHom (X := (faceComplex R hU').X n)
    (Finsupp.linearCombination R (unionTensor R hij hU hS hT hU'') ∘ₗ
      (Finsupp.supportedEquivFinsupp (M := R) (R := R) (faces U n)).toLinearMap)

theorem joinInvX_faceChain (n : ℕ) (u : faces U n) :
    ∃ (p q : ℕ) (h : p + q = n) (s : faces S p) (t : faces T q), unionFace hij hU h s t = u ∧
      joinInvX R hij hU hS hT hU' hU'' n (faceChain R u) = tensorFace R hS hT h s t := by
  refine ⟨_, _, card_choose_add_card_choose hij hU hU'' u, ⟨_, (hU'' u.1 u.2.1).choose_spec.1, rfl⟩,
    ⟨_, (hU'' u.1 u.2.1).choose_spec.2.choose_spec.1, rfl⟩,
    Subtype.ext (hU'' u.1 u.2.1).choose_spec.2.choose_spec.2, ?_⟩
  have h : Finsupp.supportedEquivFinsupp (M := R) (R := R) (faces U n) (faceChain R u) =
      single u 1 := by
    ext t
    change single u.1 (1 : R) t.1 = _
    simp only [single_apply, Subtype.ext_iff]
  refine (congrArg (Finsupp.linearCombination R (unionTensor R hij hU hS hT hU'')) h).trans
    ?_
  rw [Finsupp.linearCombination_single, one_smul]
  rfl

include hij in
theorem unionFace_injective {n p q p' q' : ℕ} (h : p + q = n) (h' : p' + q' = n) (s : faces S p)
    (t : faces T q) (s' : faces S p') (t' : faces T q')
    (e : unionFace hij hU h s t = unionFace hij hU h' s' t') :
    tensorFace R hS hT h s t = tensorFace R hS hT h' s' t' := by
  obtain ⟨s, hs, rfl⟩ := s
  obtain ⟨t, ht, rfl⟩ := t
  obtain ⟨s', hs', rfl⟩ := s'
  obtain ⟨t', ht', rfl⟩ := t'
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (union_map_injective hij (a₁ := (s, t)) (a₂ := (s', t'))
    (congrArg Subtype.val e))
  rfl

theorem joinHomX_joinInvX (n : ℕ) : joinHomX R hij hU hS hT hU' n ≫
    joinInvX R hij hU hS hT hU' hU'' n = 𝟙 _ := by
  refine tensorFace_hom_ext R hS hT fun p q h s t => ?_
  refine (congrArg (fun z => joinInvX R hij hU hS hT hU' hU'' n z)
    (joinHomX_tensorFace R hij hU hS hT hU' h s t)).trans ?_
  obtain ⟨p', q', h', s', t', e, h''⟩ :=
    joinInvX_faceChain R hij hU hS hT hU' hU'' n (unionFace hij hU h s t)
  exact h''.trans (unionFace_injective R hij hU hS hT h' h s' t' s t e)

theorem joinInvX_joinHomX (n : ℕ) : joinInvX R hij hU hS hT hU' hU'' n ≫
    joinHomX R hij hU hS hT hU' n = 𝟙 _ := by
  refine ModuleCat.hom_ext (faceChains_hom_ext R fun u => ?_)
  obtain ⟨p, q, h, s, t, e, h'⟩ := joinInvX_faceChain R hij hU hS hT hU' hU'' n u
  exact (congrArg (fun z => joinHomX R hij hU hS hT hU' n z) h').trans
    ((joinHomX_tensorFace R hij hU hS hT hU' h s t).trans
    (congrArg _ e))

/-- **The chain complex of a join is the tensor product of the chain complexes.** -/
def joinIso : HomologicalComplex.tensorObj (faceComplex R hS) (faceComplex R hT) ≅
    faceComplex R hU' :=
  HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := joinHomX R hij hU hS hT hU' n
      inv := joinInvX R hij hU hS hT hU' hU'' n
      hom_inv_id := joinHomX_joinInvX R hij hU hS hT hU' hU'' n
      inv_hom_id := joinInvX_joinHomX R hij hU hS hT hU' hU'' n })
    fun m n hmn => (joinHom R hij hU hS hT hU').comm' m n hmn

end TopComb.PosetProducts
