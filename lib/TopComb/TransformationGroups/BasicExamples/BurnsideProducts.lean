module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps
public import TopComb.BurnsideRing.Congruences
public import TopComb.BurnsideRing.Functoriality
public import TopComb.GCW.HopfTheorem.TriangularIndex

/-!
# Burnside rings: abelian groups, products of coprime order, and the index of the marks

* `TopComb.BurnsideRing.classOf_mul_classOf_of_comm`: for a finite abelian group,
  `[G/H] [G/K] = |G : H K| [G/(H ∩ K)]`.
* `TopComb.BurnsideRing.prodEquiv`: for finite groups `G₁` and `G₂` of relatively prime orders,
  `A(G₁) ⊗ A(G₂) ≅ A(G₁ × G₂)` by `[S] ⊗ [T] ↦ [S × T]`.
* `TopComb.BurnsideRing.index_range_ghostHom`: the image of `A(G)` in `∏_{(H)} ℤ` has index
  `∏_{(H)} |WH|`.

These are Exercises 5, 6 and 7 of I.(2.19) of T. tom Dieck, *Transformation Groups*.
-/

@[expose] public section

open MulAction TensorProduct

namespace TopComb.BurnsideRing

universe u

/-! ### Abelian groups -/

section Comm

variable {G : Type u} [CommGroup G] [Finite G]

/-- In an abelian group, `(G/H)^L` is `G/H` if `L ≤ H` and empty otherwise. -/
theorem mark_classOf_quotient_of_comm (L H : Subgroup G) [Decidable (L ≤ H)] :
    mark L (classOf (G ⧸ H)) = if L ≤ H then (H.index : ℤ) else 0 := by
  rw [mark_classOf]
  split_ifs with h
  · have : fixedPointsSet L (G ⧸ H) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [mk_mem_fixedPointsSet_quotient_iff]
      intro l hl
      obtain ⟨x, hx, rfl⟩ := hl
      simpa [MulAut.smul_def] using h hx
    rw [this, Nat.card_congr (Equiv.Set.univ _), Subgroup.index]
  · have : IsEmpty (fixedPointsSet L (G ⧸ H)) := by
      refine ⟨fun ⟨x, hx⟩ => h ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [mk_mem_fixedPointsSet_quotient_iff] at hx
      intro l hl
      simpa [MulAut.smul_def] using hx ⟨l, hl, rfl⟩
    simp

omit [Finite G] in
/-- For subgroups `H`, `K` of an abelian group, `|G : H| |G : K| = |G : H K| |G : H ∩ K|`. -/
theorem index_mul_index_of_comm (H K : Subgroup G) :
    H.index * K.index = (H ⊔ K).index * (H ⊓ K).index := by
  rw [Subgroup.index_inf, ← Subgroup.relIndex_sup_right, mul_left_comm, mul_comm _ K.index,
    mul_comm K.index, ← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ K), sup_comm K H]
  ring

/-- In the Burnside ring of a finite abelian group, `[G/H] [G/K] = |G : H K| [G/(H ∩ K)]`. -/
theorem classOf_mul_classOf_of_comm (H K : Subgroup G) :
    (classOf (G ⧸ H) * classOf (G ⧸ K) : BurnsideRing G) =
      (H ⊔ K).index • classOf (G ⧸ (H ⊓ K)) := by
  classical
  refine ext_mark fun L => ?_
  rw [map_mul, map_nsmul, mark_classOf_quotient_of_comm, mark_classOf_quotient_of_comm,
    mark_classOf_quotient_of_comm, nsmul_eq_mul, le_inf_iff]
  by_cases h1 : L ≤ H <;> by_cases h2 : L ≤ K <;> simp only [h1, h2, ite_true, ite_false, and_true,
    and_false, mul_zero, zero_mul]
  exact_mod_cast index_mul_index_of_comm H K

end Comm

/-! ### The index of the image of the marks -/

section Index

variable {G : Type u} [Group G] [Finite G]

/-- The image of `φ = (φ_H) : A(G) → ∏_{(H)} ℤ` is a subgroup of index `∏_{(H)} |WH|`. -/
theorem index_range_ghostHom [Fintype (OrbitType G)] :
    (ghostHom : BurnsideRing G →+* (OrbitType G → ℤ)).toAddMonoidHom.range.index =
      ∏ o : OrbitType G, o.weylCard := by
  classical
  let D : AddSubgroup (OrbitType G → ℤ) := AddSubgroup.pi Set.univ fun o =>
    AddSubgroup.zmultiples (o.weylCard : ℤ)
  have hD (f : OrbitType G → ℤ) : f ∈ D ↔ ∀ o, (o.weylCard : ℤ) ∣ f o := by
    simp [D, AddSubgroup.mem_pi, Int.mem_zmultiples_iff]
  have h1 : D.index = ∏ o : OrbitType G, o.weylCard := by
    refine index_eq_prod_of_triangular D _ (fun i j => j = i) (fun _ => 0) (fun _ _ h => .inl h)
      (fun s hs i _ => (hD s).1 hs i) fun i => ⟨Pi.single i (i.weylCard : ℤ), ?_, by simp, ?_⟩
    · refine (hD _).2 fun o => ?_
      by_cases h : o = i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · exact fun j hj => Pi.single_eq_of_ne (fun h => hj h.symm) _
  let e : (OrbitType G → ℤ) ≃+ (OrbitType G → ℤ) := ghostBasis.equivFun.toAddEquiv
  have h2 : (ghostHom : BurnsideRing G →+* (OrbitType G → ℤ)).toAddMonoidHom.range =
      D.comap e.toAddMonoidHom := by
    ext f
    rw [AddSubgroup.mem_comap, hD]
    constructor
    · rintro ⟨x, rfl⟩ o
      have : e (ghostHom x) = fun o => coeff x o * o.weylCard := by
        refine (LinearEquiv.eq_symm_apply ghostBasis.equivFun).1 ?_
        rw [Module.Basis.equivFun_symm_apply]
        conv_lhs => rw [← sum_coeff_smul_orbitClass x, map_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [map_zsmul, ghostBasis_apply, mul_smul, weylCard_smul_ghostBasisFun]
      change (o.weylCard : ℤ) ∣ e (ghostHom x) o
      rw [this]
      exact dvd_mul_left _ _
    · intro h
      choose a ha using h
      refine ⟨∑ o, a o • orbitClass o, ?_⟩
      change ghostHom _ = f
      rw [map_sum, ← ghostBasis.sum_equivFun f]
      refine Finset.sum_congr rfl fun o _ => ?_
      have : ghostBasis.equivFun f o = o.weylCard * a o := ha o
      rw [map_zsmul, ghostBasis_apply, this, mul_comm, mul_smul, weylCard_smul_ghostBasisFun]
  rw [h2, AddSubgroup.index_comap_of_surjective _ e.surjective, h1]

end Index

/-! ### Products of groups of relatively prime orders -/

section Products

variable {G₁ G₂ : Type u} [Group G₁] [Group G₂]

/-- `(G₁ × G₂)/(H × K)` is the product of `G₁/H` and `G₂/K`, with the actions of `G₁ × G₂` through
the projections. -/
noncomputable def prodQuotientGSetEquiv (H : Subgroup G₁) (K : Subgroup G₂) :
    GSetEquiv (G₁ × G₂) ((G₁ × G₂) ⧸ H.prod K)
      (ResGSet (MonoidHom.fst G₁ G₂) (G₁ ⧸ H) × ResGSet (MonoidHom.snd G₁ G₂) (G₂ ⧸ K)) where
  toEquiv := Equiv.ofBijective
    (Quotient.lift (fun g : G₁ × G₂ => ((g.1 : G₁ ⧸ H), (g.2 : G₂ ⧸ K))) fun a b hab =>
      have h := Subgroup.mem_prod.1 (QuotientGroup.leftRel_apply.1 hab)
      Prod.ext (QuotientGroup.eq.2 h.1) (QuotientGroup.eq.2 h.2)) <| by
    constructor
    · intro p q hab
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      have h : ((a.1 : G₁ ⧸ H), (a.2 : G₂ ⧸ K)) = ((b.1 : G₁ ⧸ H), (b.2 : G₂ ⧸ K)) := hab
      rw [Prod.mk.injEq] at h
      exact QuotientGroup.eq.2 (Subgroup.mem_prod.2
        ⟨QuotientGroup.eq.1 h.1, QuotientGroup.eq.1 h.2⟩)
    · rintro ⟨p, q⟩
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (s := H) p
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (s := K) q
      exact ⟨((a, b) : G₁ × G₂), Prod.ext ha hb⟩
  map_smul' g p := Quotient.inductionOn p fun a => rfl

/-- If the orders of `G₁` and `G₂` are relatively prime, every subgroup of `G₁ × G₂` is a product
of subgroups. -/
theorem eq_prod_map_of_coprime
    (h : (Nat.card G₁).Coprime (Nat.card G₂)) (L : Subgroup (G₁ × G₂)) :
    L = (L.map (MonoidHom.fst G₁ G₂)).prod (L.map (MonoidHom.snd G₁ G₂)) := by
  have h1 : ∀ a b, (a, b) ∈ L → (a, 1) ∈ L ∧ (1, b) ∈ L := by
    intro a b hab
    obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder h 1 0
    have hpow : ((a, b) : G₁ × G₂) ^ n = (a, 1) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.pow_fst, ← pow_mod_natCard, hn1, pow_mod_natCard, pow_one]
      · rw [Prod.pow_snd, ← pow_mod_natCard, hn2, pow_mod_natCard, pow_zero]
    have ha : ((a, 1) : G₁ × G₂) ∈ L := hpow ▸ L.pow_mem hab n
    refine ⟨ha, ?_⟩
    simpa using L.mul_mem (L.inv_mem ha) hab
  refine le_antisymm (Subgroup.le_prod_iff.2 ⟨le_rfl, le_rfl⟩) fun ⟨a, b⟩ hab => ?_
  obtain ⟨⟨⟨a, b'⟩, ha, rfl⟩, ⟨a', b⟩, hb, rfl⟩ := Subgroup.mem_prod.1 hab
  simpa using L.mul_mem (h1 _ _ ha).1 (h1 _ _ hb).2

/-- The class of `H × K` for conjugacy classes `(H)` and `(K)`. -/
def prodOrbitType (p : OrbitType G₁ × OrbitType G₂) : OrbitType (G₁ × G₂) :=
  Quotient.map₂ Subgroup.prod (by
    rintro H _ ⟨g, rfl⟩ K _ ⟨k, rfl⟩
    refine ⟨(g, k), ?_⟩
    ext ⟨a, b⟩
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_prod, ← map_inv,
      MulAut.smul_def, MulAut.conj_apply]
    rfl) p.1 p.2

theorem prodOrbitType_mk (H : Subgroup G₁) (K : Subgroup G₂) :
    prodOrbitType (OrbitType.mk H, OrbitType.mk K) = OrbitType.mk (H.prod K) :=
  rfl

theorem prodOrbitType_injective :
    Function.Injective (prodOrbitType : OrbitType G₁ × OrbitType G₂ → _) := by
  rintro ⟨o, p⟩ ⟨o', p'⟩ h
  induction o using OrbitType.ind with | h H =>
  induction p using OrbitType.ind with | h K =>
  induction o' using OrbitType.ind with | h H' =>
  induction p' using OrbitType.ind with | h K' =>
  rw [prodOrbitType_mk, prodOrbitType_mk, OrbitType.mk_eq_mk_iff] at h
  obtain ⟨⟨g, k⟩, hg⟩ := h
  have hg' : ∀ a b, (g⁻¹ * a * g ∈ H ∧ k⁻¹ * b * k ∈ K) ↔ (a ∈ H' ∧ b ∈ K') := by
    intro a b
    rw [← Subgroup.mem_prod (p := (a, b)) (H := H'), ← hg,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
      inv_inv, Subgroup.mem_prod]
    rfl
  refine Prod.ext (OrbitType.mk_eq_mk_iff.2 ⟨g, ?_⟩) (OrbitType.mk_eq_mk_iff.2 ⟨k, ?_⟩)
  · ext a
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv]
    simpa using hg' a 1
  · ext b
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, inv_inv]
    simpa using hg' 1 b

theorem prodOrbitType_surjective (h : (Nat.card G₁).Coprime (Nat.card G₂)) :
    Function.Surjective (prodOrbitType : OrbitType G₁ × OrbitType G₂ → _) := fun o => by
  induction o using OrbitType.ind with | h L =>
  exact ⟨(OrbitType.mk _, OrbitType.mk _), congrArg OrbitType.mk (eq_prod_map_of_coprime h L).symm⟩

variable [Finite G₁] [Finite G₂]

variable (G₁ G₂) in
/-- The ring homomorphism `A(G₁) ⊗ A(G₂) → A(G₁ × G₂)`, the product of the restrictions along the
two projections. -/
noncomputable def prodHom : BurnsideRing G₁ ⊗[ℤ] BurnsideRing G₂ →ₐ[ℤ] BurnsideRing (G₁ × G₂) :=
  Algebra.TensorProduct.productMap (res (MonoidHom.fst G₁ G₂)).toIntAlgHom
    (res (MonoidHom.snd G₁ G₂)).toIntAlgHom

theorem prodHom_tmul (x : BurnsideRing G₁) (y : BurnsideRing G₂) :
    prodHom G₁ G₂ (x ⊗ₜ y) = res (MonoidHom.fst G₁ G₂) x * res (MonoidHom.snd G₁ G₂) y :=
  rfl

/-- The class `[S] ⊗ [T]` goes to `[S × T]`, on which `(g, h)` acts by `(g s, h t)`. -/
theorem prodHom_classOf (S T : Type*) [MulAction G₁ S] [MulAction G₂ T] [Finite S] [Finite T] :
    prodHom G₁ G₂ (classOf S ⊗ₜ classOf T) =
      classOf (ResGSet (MonoidHom.fst G₁ G₂) S × ResGSet (MonoidHom.snd G₁ G₂) T) := by
  rw [prodHom_tmul, res_classOf, res_classOf, classOf_prod]

theorem prodHom_orbitClass (o : OrbitType G₁) (p : OrbitType G₂) :
    prodHom G₁ G₂ (orbitClass o ⊗ₜ orbitClass p) = orbitClass (prodOrbitType (o, p)) := by
  induction o using OrbitType.ind with | h H =>
  induction p using OrbitType.ind with | h K =>
  rw [← classOf_quotient, ← classOf_quotient, prodHom_classOf, prodOrbitType_mk, ← classOf_quotient]
  exact (classOf_congr (prodQuotientGSetEquiv H K)).symm

/-- If the orders of `G₁` and `G₂` are relatively prime, then `A(G₁) ⊗ A(G₂) → A(G₁ × G₂)` is
bijective: it maps the basis `[G₁/H] ⊗ [G₂/K]` to the basis `[(G₁ × G₂)/(H × K)]`. -/
theorem prodHom_bijective (h : (Nat.card G₁).Coprime (Nat.card G₂)) :
    Function.Bijective (prodHom G₁ G₂) := by
  let e : OrbitType G₁ × OrbitType G₂ ≃ OrbitType (G₁ × G₂) :=
    Equiv.ofBijective _ ⟨prodOrbitType_injective, prodOrbitType_surjective h⟩
  let b := (basis (G := G₁)).tensorProduct (basis (G := G₂))
  let f : BurnsideRing G₁ ⊗[ℤ] BurnsideRing G₂ ≃ₗ[ℤ] BurnsideRing (G₁ × G₂) := b.equiv basis e
  have hf : f.toLinearMap = (prodHom G₁ G₂).toLinearMap := by
    refine b.ext fun ⟨o, p⟩ => ?_
    simp only [LinearEquiv.coe_coe, f, Module.Basis.equiv_apply, basis_apply,
      AlgHom.toLinearMap_apply]
    simp only [b, Module.Basis.tensorProduct_apply, basis_apply, prodHom_orbitClass]
    rfl
  have : ⇑(prodHom G₁ G₂) = f := funext fun x => (LinearMap.congr_fun hf x).symm
  rw [this]
  exact f.bijective

/-- **`A(G₁ × G₂) ≅ A(G₁) ⊗ A(G₂)`** for finite groups of relatively prime orders. -/
noncomputable def prodEquiv (h : (Nat.card G₁).Coprime (Nat.card G₂)) :
    BurnsideRing G₁ ⊗[ℤ] BurnsideRing G₂ ≃ₐ[ℤ] BurnsideRing (G₁ × G₂) :=
  AlgEquiv.ofBijective (prodHom G₁ G₂) (prodHom_bijective h)

end Products

end TopComb.BurnsideRing
