module

public import TopComb.HomPlus.FirstPageArcs
public import TopComb.HomPlus.HomSpectralSequence

/-!
# The classes of `Hom(T, K_n)` given by a vertex of an edge

For a vertex `v` of a finite graph `T` the cochain `pointCochain v x` of `Hom(T, K_n)` has the value
`x` on the cells `η` with `η v = {1, …, n - 1}` and `|η u| = 1` for `u ≠ v`, and the value `0` on
the other cells. Up to signs this is the cochain `σ_{v}^S` with the support `S = V(T)`.

* `ProductComplex.exists_comapCochain_pointCochain`: these cochains are natural, up to signs, for
  strictly monotone maps of the vertices.
* `JoinComplex.cohomologous_arcCochain_iff`: the cochain `σ_{v}^S(x)` is the coboundary of a
  function on the cells with support `S` if and only if the cochain `pointCochain v x` of `Hom(T[S],
  K_n)` is a coboundary.
* `HomComplex.HomSp.isCob_comapCochains_of_comp`: for homomorphisms `F ∘ g = g'` of graphs, where
  `g` and `g'` are injective and `F` is arbitrary, a cocycle that becomes a coboundary under `g`
  becomes a coboundary under `g'`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.3.2, pp. 356–357.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory

namespace TopComb

universe u

/-! ### Coboundaries -/

section Coboundary

variable {R : Type u} [CommRing R] {K L : CochainComplex (ModuleCat.{u} R) ℕ} {q : ℕ}

variable (K) in
/-- The element `z` of degree `q` is a coboundary. -/
def IsCob (z : K.X q) : Prop := ∃ y, K.d ((ComplexShape.up ℕ).prev q) q y = z

theorem IsCob.map (φ : K ⟶ L) {z : K.X q} (h : IsCob K z) : IsCob L (φ.f q z) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨φ.f _ y, ConcreteCategory.congr_hom (φ.comm _ q) y⟩

theorem isCob_zsmul_iff (s : ℕ) {z : K.X q} : IsCob K ((-1 : ℤ) ^ s • z) ↔ IsCob K z := by
  have key : ∀ {z : K.X q}, IsCob K z → IsCob K ((-1 : ℤ) ^ s • z) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(-1 : ℤ) ^ s • y, map_zsmul _ _ _⟩
  refine ⟨fun h => ?_, key⟩
  have h' := key h
  rwa [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] at h'

/-- The cohomology class of a cocycle. -/
def cocycleClass (z : K.X q) (hz : K.d q (q + 1) z = 0) : K.homology q :=
  K.moduleCatHomologyClass (CochainComplex.next ℕ q) (LinearMap.toSpanSingleton R (K.X q) z)
    (fun a => by rw [LinearMap.toSpanSingleton_apply, map_smul, hz, smul_zero]) 1

theorem cocycleClass_eq_zero_iff (z : K.X q) (hz : K.d q (q + 1) z = 0) :
    cocycleClass z hz = 0 ↔ IsCob K z := by
  refine (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff K (CochainComplex.next ℕ q) _ _ rfl
    1).trans ?_
  rw [LinearMap.toSpanSingleton_apply, one_smul]
  rfl

theorem homologyMap_cocycleClass (φ : K ⟶ L) (z : K.X q) (hz : K.d q (q + 1) z = 0)
    (hz' : L.d q (q + 1) (φ.f q z) = 0) :
    HomologicalComplex.homologyMap φ q (cocycleClass z hz) = cocycleClass (φ.f q z) hz' :=
  HomologicalComplex.homologyMap_moduleCatHomologyClass (CochainComplex.next ℕ q) _ _ φ _ _
    LinearMap.id (fun a => by
      rw [LinearMap.toSpanSingleton_apply, map_smul]
      rfl) 1

theorem d_map_eq_zero (φ : K ⟶ L) {z : K.X q} (hz : K.d q (q + 1) z = 0) :
    L.d q (q + 1) (φ.f q z) = 0 := by
  have h := ConcreteCategory.congr_hom (φ.comm q (q + 1)) z
  exact h.trans ((congrArg (φ.f (q + 1)) hz).trans (map_zero _))

end Coboundary

/-- **Cocycles and arbitrary homomorphisms.** Let `F ∘ g = g'` for homomorphisms of relations, where
`g` and `g'` are injective. A cocycle that becomes a coboundary under `g` becomes a coboundary under
`g'`. -/
theorem HomComplex.HomSp.isCob_comapCochains_of_comp {V₀ V V' W : Type} [Fintype V₀] [LinearOrder
    V₀]
    [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] [Fintype W] [LinearOrder W]
    {r₀ : V₀ → V₀ → Prop} {r : V → V → Prop} {r' : V' → V' → Prop} {s : W → W → Prop} {R : Type}
    [CommRing R] {M : ModuleCat.{0} R} {q : ℕ} (g : r₀ →r r) (hg : Function.Injective g)
    (g' : r₀ →r r') (hg' : Function.Injective g') (F : r →r r') (hF : F.comp g = g')
    {z : (cochains r₀ s M).X q} (hz : (cochains r₀ s M).d q (q + 1) z = 0)
    (h : IsCob (cochains r s M) ((comapCochains s M g hg).f q z)) :
    IsCob (cochains r' s M) ((comapCochains s M g' hg').f q z) := by
  have hz₁ := d_map_eq_zero (comapCochains s M g hg) hz
  have hz₂ := d_map_eq_zero (comapCochains s M g' hg') hz
  rw [← cocycleClass_eq_zero_iff _ hz₁, ← homologyMap_cocycleClass _ z hz] at h
  rw [← cocycleClass_eq_zero_iff _ hz₂, ← homologyMap_cocycleClass _ z hz]
  set c := cocycleClass z hz
  obtain ⟨a, ha⟩ : ∃ a, (cohomologyIso r₀ s M q).hom a = c :=
    ⟨(cohomologyIso r₀ s M q).inv c, by simp⟩
  have key : ∀ {V₁ : Type} [Fintype V₁] [LinearOrder V₁] {r₁ : V₁ → V₁ → Prop} (k : r₀ →r r₁)
      (hk : Function.Injective k), HomologicalComplex.homologyMap (comapCochains s M k hk) q c = 0 ↔
        Postnikov.pull (comap (s := s) k) M q a = 0 := by
    intro V₁ _ _ r₁ k hk
    have h₁ := ConcreteCategory.congr_hom (pull_comap (s := s) (M := M) (n := q) k hk) a
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ha] at h₁
    rw [← h₁]
    exact map_eq_zero_iff _ (cohomologyIso r₁ s M q).toLinearEquiv.injective
  rw [key] at h ⊢
  subst hF
  rw [comap_comp]
  exact (Postnikov.pull_comp _ _ _ _ _).trans ((congrArg _ h).trans (map_zero _))

/-! ### The cochain of a vertex -/

namespace ProductComplex

variable {V V' W : Type u} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V'] [Fintype W]
  [LinearOrder W] {R : Type u} [CommRing R] {K : ProductComplex V W} {K' : ProductComplex V' W}
  {M : ModuleCat.{u} R} {ω : W} {v : V} {q : ℕ}

/-- The factor of `η` at `v` is the set of all elements except for `ω`, the others have one element.
-/
def IsPointCell (ω : W) (v : V) (η : V → NonemptyFinset W) : Prop :=
  (η v).1 = univ.erase ω ∧ ∀ u ≠ v, #(η u).1 = 1

omit [Fintype V] in
theorem IsPointCell.card_eq {η : V → NonemptyFinset W} (h : IsPointCell ω v η) (u : V) :
    #(η u).1 = if u = v then Fintype.card W - 1 else 1 := by
  split_ifs with hu
  · rw [hu, h.1, card_erase_of_mem (mem_univ ω), card_univ]
  · exact h.2 u hu

omit [LinearOrder V] in
theorem IsPointCell.dim_eq {η : V → NonemptyFinset W} (h : IsPointCell ω v η) :
    dim η = Fintype.card W - 2 := by
  rw [dim, sum_eq_single v (fun u _ hu => by rw [h.2 u hu, Nat.sub_self])
    fun h => (h (mem_univ v)).elim, h.1,
    card_erase_of_mem (mem_univ ω), card_univ]
  omega

open scoped Classical in
variable (K M ω v q) in
/-- The cochain with the value `x` on the cells `η` with `η v = W ∖ {ω}` and `|η u| = 1` for `u ≠
v`. -/
def pointCochain (x : M) : K.Cell q → M := fun η => if IsPointCell ω v η.1 then x else 0

omit [LinearOrder V] in
theorem pointCochain_of_mem (x : M) {η : K.Cell q} (h : IsPointCell ω v η.1) :
    pointCochain K M ω v q x η = x := ite_eq_left h

omit [LinearOrder V] in
theorem pointCochain_of_not (x : M) {η : K.Cell q} (h : ¬ IsPointCell ω v η.1) :
    pointCochain K M ω v q x η = 0 := ite_eq_right h

/-- A cochain that has the value `± x` on the cells of the vertex `v`, with a sign that depends on
the numbers of elements only, and the value `0` on the other cells is `± pointCochain v x`. -/
theorem exists_eq_pointCochain (x : M) (f : K.Cell q → M) (e : K.Cell q → ℕ)
    (he : ∀ η θ : K.Cell q, (∀ u, #(η.1 u).1 = #(θ.1 u).1) → (-1 : ℤ) ^ e η = (-1) ^ e θ)
    (h₁ : ∀ η : K.Cell q, IsPointCell ω v η.1 → f η = (-1 : ℤ) ^ e η • x)
    (h₂ : ∀ η : K.Cell q, ¬ IsPointCell ω v η.1 → f η = 0) :
    ∃ s : ℕ, f = (-1 : ℤ) ^ s • pointCochain K M ω v q x := by
  by_cases h : ∃ η : K.Cell q, IsPointCell ω v η.1
  · obtain ⟨θ, hθ⟩ := h
    refine ⟨e θ, funext fun η => ?_⟩
    rw [Pi.smul_apply]
    by_cases hη : IsPointCell ω v η.1
    · rw [h₁ η hη, pointCochain_of_mem x hη, he η θ fun u => by
        rw [IsPointCell.card_eq hη, IsPointCell.card_eq hθ]]
    · rw [h₂ η hη, pointCochain_of_not x hη, smul_zero]
  · refine ⟨0, funext fun η => ?_⟩
    have hη : ¬ IsPointCell ω v η.1 := fun h' => h ⟨η, h'⟩
    rw [Pi.smul_apply, h₂ η hη, pointCochain_of_not x hη, smul_zero]

/-- **Naturality of the cochains of vertices** for injective maps of the indices, up to signs. -/
theorem exists_comapCochain_pointCochain {g : V → V'} (hg : Function.Injective g)
    (h : ∀ η ∈ K', comapCell g W η ∈ K) (x : M) :
    ∃ s : ℕ, ((comapCochain M g hg h).f q (pointCochain K M ω v q x) : K'.Cell q → M) =
      (-1 : ℤ) ^ s • pointCochain K' M ω (g v) q x := by
  refine exists_eq_pointCochain x _
    (fun η => inversions g univ fun u v => (#(η.1 (g u)).1 - 1) * (#(η.1 (g v)).1 - 1))
    (fun η θ h' => comapSign_congr fun u => h' (g u)) (fun η hη => ?_) fun η hη => ?_
  · refine (comapCochain_f_apply hg h _ η).trans (congrArg _ ?_)
    have hc : IsPointCell ω v (comapCell g W η.1) :=
      ⟨hη.1, fun u hu => hη.2 (g u) (hg.ne hu)⟩
    rw [cochainValue_of_mem _ (h _ η.2.1) (by rw [hc.dim_eq, ← hη.dim_eq, η.2.2])]
    exact pointCochain_of_mem x hc
  · refine (comapCochain_f_apply hg h _ η).trans ((congrArg _ ?_).trans (smul_zero _))
    by_cases hd : dim (comapCell g W η.1) = q
    swap
    · exact dite_eq_right fun h' => hd h'.2
    rw [cochainValue_of_mem _ (h _ η.2.1) hd]
    refine pointCochain_of_not x fun hc => hη ⟨hc.1, fun u hu => ?_⟩
    by_cases hr : u ∈ Set.range g
    · obtain ⟨u, rfl⟩ := hr
      exact hc.2 u fun h' => hu (congrArg g h')
    · by_contra hne
      have := dim_comapCell_lt hg hr (lt_of_le_of_ne (η.1 u).2.card_pos (Ne.symm hne))
      rw [hd, η.2.2] at this
      exact this.false

end ProductComplex

namespace JoinComplex

open ProductComplex

/-! ### The cochains `σ_{v}^S` -/

section General

variable {V W : Type} [Fintype V] [LinearOrder V] [LinearOrder W] [Fintype W] {r : V → V → Prop}
  {s : W → W → Prop} {R : Type} [CommRing R] {M : ModuleCat.{0} R} {S : Finset V} {v : V} {ω : W}

/-- **The cochains `σ_{v}^S` and the cochains of vertices.** Let `σ_{v}^S(x)` be a cocycle on the
cells with support `S`. The cochain `pointCochain v x` of `Hom(r|_S, s)` is a cocycle, and it is a
coboundary if and only if `σ_{v}^S(x)` is the coboundary of a function on the cells with support
`S`. -/
theorem cohomologous_arcCochain_iff (hW : 2 ≤ Fintype.card W) (hv : v ∈ S) (x : M)
    (hd : suppCob (homPlusCells r s) S (arcCochain (homPlusCells r s) S ω {v} x) = 0) :
    (HomComplex.HomSp.cochains (relOn r S) s M).d (Fintype.card W - 2) (Fintype.card W - 2 + 1)
        (pointCochain (homCells (relOn r S) s) M ω ⟨v, hv⟩ (Fintype.card W - 2) x) = 0 ∧
      (IsCob (HomComplex.HomSp.cochains (relOn r S) s M)
        (pointCochain (homCells (relOn r S) s) M ω ⟨v, hv⟩ (Fintype.card W - 2) x) ↔
      Cohomologous (homPlusCells r s) S (arcCochain (homPlusCells r s) S ω {v} x) 0) := by
  set L := homPlusCells r s
  set f := arcCochain L S ω {v} x with hf
  set q := Fintype.card W - 2 with hq
  obtain ⟨p, hp⟩ : ∃ p, #S = p + 1 := ⟨#S - 1, by
    have := card_pos.2 ⟨v, hv⟩
    omega⟩
  have hfs : Supported L S f := supported_arcCochain _ _
  have hfl : HasLevel L (p + 1) f := fun η h => hfs η fun h' => h ⟨h'.1, by rw [h'.2, hp]⟩
  let X : L.Cell (q + p) → M := fun η => f η.1
  have hX : valueAt X = f := valueAt_comp_val fun η hη => by
    by_contra h
    have h₁ : η ∈ L ∧ supp η = S := by
      by_contra h'
      exact h (hfs η h')
    have h₂ : IsPattern S {v} (fun _ => univ.erase ω) η := by
      by_contra h'
      exact h (patternCochain_of_not x h')
    refine hη ⟨h₁.1, ?_⟩
    rw [size_eq_sum_supp, h₁.2, ← add_sum_erase _ _ hv, h₂.1 v (mem_singleton_self v),
      card_erase_of_mem (mem_univ ω), card_univ, sum_congr rfl fun u hu => h₂.2 u (mem_of_mem_erase
          hu)
        fun h => ne_of_mem_erase hu (mem_singleton.1 h), sum_const, card_erase_of_mem hv, hp]
    simp only [smul_eq_mul, mul_one]
    omega
  have hcob : ∀ S' : Finset V, #S' = p + 1 → S' ≠ S → cut L S' f = 0 ∧ suppCob L S' f = 0 := by
    intro S' hS' hne
    refine ⟨funext fun η => ?_, funext fun η => ?_⟩
    · by_cases h : η ∈ L ∧ supp η = S'
      · rw [cut_of_mem h.1 h.2]
        exact hfs η fun h' => hne (h.2.symm.trans h'.2)
      · exact cut_of_not h _
    · by_cases h : η ∈ L ∧ supp η = S'
      · rw [suppCob_apply h.1 h.2]
        refine sum_eq_zero fun u _ => sum_eq_zero fun w _ => ?_
        rw [hfs _ fun h' => ?_, smul_zero]
        exact hne (eq_of_subset_of_card_le (by
          rw [← h'.2, ← h.2]
          exact supp_eraseAt_subset η u w) (by rw [hp, hS'])).symm
      · exact suppCob_of_not h _
  have hXZ : X ∈ CochainFiltration.natZ (suppFiltration R L M) 1 p (q + p) := by
    refine mem_natZ_one_iff.2 ?_
    rw [hX]
    refine ⟨fun η hη => hfl η fun h => by omega, fun η hη => ?_⟩
    have h₀ : level (p + 1) (cellCob L f) = 0 :=
      (hasLevel_level_cellCob _).ext hasLevel_zero fun S' hS' => by
        rw [level_cut hS', cut_cellCob, map_zero]
        by_cases h : S' = S
        · rw [h, hd]
        · exact (hcob S' hS' h).2
    rw [cellCob_eq_level_add_level hfl, h₀, zero_add]
    exact level_of_ne (by omega) _
  -- the class in the first page
  have h₁ : LevelCohomologous L (p + 1) (level (p + 1) f) 0 ↔ Cohomologous L S f 0 := by
    rw [hfl.level_eq, levelCohomologous_iff hfl hasLevel_zero]
    constructor
    · intro h
      have := h S hp
      rwa [cut_eq_self hfs, map_zero] at this
    · intro h S' hS'
      rw [map_zero]
      by_cases h' : S' = S
      · rw [h', cut_eq_self hfs]
        exact h
      · rw [(hcob S' hS' h').1]
        exact .refl _
  have hN : (p : ℤ) + q = (q + p : ℕ) := by push_cast; ring
  have h₂ := firstClass_eq_zero_iff hN X hXZ
  rw [hX, h₁] at h₂
  let S₀ : SuppSets V p := ⟨S, hp⟩
  have hent : ∀ S' : SuppSets V p, S' ≠ S₀ → entryMap R L M p q X S' = 0 := by
    intro S' hS'
    funext η
    rw [entryMap_apply]
    refine (congrArg _ (hfs _ fun h' => hS' (Subtype.ext ?_))).trans (smul_zero _)
    exact (supp_zeroExt_of_full fun v => (η.1 v).2).symm.trans h'.2
  have h₃ : firstClass R L M hN ⟨X, hXZ⟩ = 0 ↔
      IsCob (suppCochains R L M S) (entryMap R L M p q X S₀) := by
    rw [← (firstPageEquiv R L M p q).map_eq_zero_iff, firstPageEquiv_natClass, funext_iff]
    constructor
    · exact fun h => (entryClass_apply_eq_zero_iff ⟨X, hXZ⟩ S₀).1 (h S₀)
    · intro h S'
      refine (entryClass_apply_eq_zero_iff ⟨X, hXZ⟩ S').2 ?_
      by_cases h' : S' = S₀
      · subst h'
        exact h
      · refine ⟨0, ?_⟩
        rw [map_zero]
        exact (hent S' h').symm
  -- the comparison of the cochains
  obtain ⟨a, ha⟩ : ∃ a : ℕ, entryMap R L M p q X S₀ =
      (-1 : ℤ) ^ a • pointCochain (L.onSupport S).fullCells M ω ⟨v, hv⟩ q x := by
    refine exists_eq_pointCochain x _ (fun η => evenCard fun v => (η.1 v).1) (fun η θ h => ?_)
      (fun η hη => ?_) fun η hη => ?_
    · simp only [evenCard, h]
    · rw [entryMap_apply]
      refine congrArg _ (patternCochain_of_pattern x η.2.1
        (supp_zeroExt_of_full fun v => (η.1 v).2) ⟨fun u hu => ?_, fun u hu hu' => ?_⟩)
      · rw [mem_singleton.1 hu]
        exact (zeroExt_coe (S := S) _ ⟨v, hv⟩).trans hη.1
      · refine (congrArg card (zeroExt_coe (S := S) _ ⟨u, hu⟩)).trans (hη.2 _ fun h => ?_)
        exact hu' (mem_singleton.2 (congrArg Subtype.val h))
    · rw [entryMap_apply]
      refine (congrArg _ (patternCochain_of_not x fun hP => hη ⟨?_, fun u hu => ?_⟩)).trans
        (smul_zero _)
      · exact (zeroExt_coe (S := S) _ ⟨v, hv⟩).symm.trans (hP.1 v (mem_singleton_self v))
      · exact (congrArg card (zeroExt_coe (S := S) _ u)).symm.trans
          (hP.2 u u.2 fun h => hu (Subtype.ext (mem_singleton.1 h)))
  have hcocycle := d_entryMap_eq_zero ⟨X, hXZ⟩ S₀
  let z : (suppCochains R L M S).X q := pointCochain (L.onSupport S).fullCells M ω ⟨v, hv⟩ q x
  let z' : (suppCochains R L M S).X q := entryMap R L M p q X S₀
  replace ha : z' = (-1 : ℤ) ^ a • z := ha
  have hz : (suppCochains R L M S).d q (q + 1) z = 0 := by
    have h₄ : z = (-1 : ℤ) ^ a • ((-1 : ℤ) ^ a • z) := by
      rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    rw [h₄, ← ha, map_zsmul]
    exact (congrArg ((-1 : ℤ) ^ a • ·) hcocycle).trans (smul_zero _)
  have hφ : (suppHomIso r s M S).hom.f q z =
      pointCochain (homCells (relOn r S) s) M ω ⟨v, hv⟩ q x :=
    funext fun η => cellCochainCongr_hom_f_apply _ _ η
  have hψ : (suppHomIso r s M S).inv.f q ((suppHomIso r s M S).hom.f q z) = z :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (suppHomIso r s M S).hom_inv_id q) z
  rw [← hφ, ← h₂, h₃, show entryMap R L M p q X S₀ = (-1 : ℤ) ^ a • z from ha, isCob_zsmul_iff]
  refine ⟨d_map_eq_zero _ hz, fun h => ?_, IsCob.map _⟩
  have := h.map (suppHomIso r s M S).inv
  rwa [hψ] at this

end General

end JoinComplex

end TopComb
