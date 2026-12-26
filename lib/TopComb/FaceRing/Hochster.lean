module

public import Mathlib.Data.Finsupp.Interval
public import TopComb.FaceRing.KoszulHomology

/-!
# Hochster's formula

M. Hochster, *Cohen–Macaulay rings, combinatorics, and simplicial complexes*, in: Ring Theory II,
Dekker, 1977, 171–223. Let `K` be a complex on a finite vertex set, `k` a field and `S` the polynomial
ring in the vertices. The dimension of `Tor_i^S(k[K], k)` is the sum, over the sets `W` of vertices,
of the dimensions of the reduced homology in degree `|W| - i - 1` of the subcomplex of the faces
contained in `W`. Here the homology of the Koszul complex of the face ring for the variables
(`TopComb.FaceRing.koszulHomology`) takes the place of `Tor`; the formula for `Tor` itself is
`TopComb.MonomialIdeals.finrank_tor_faceRing`.

* `TopComb.FaceRing.finrank_koszulHomology`: **Hochster's formula**.
* `TopComb.FaceRing.koszulHomologyEquiv`: the isomorphism of the Koszul homology with the product of
  the dual spaces of the reduced homology.
* `TopComb.FaceRing.fineCochain`: the cochain of the coefficients of a Koszul chain whose fine degree
  is the squarefree monomial `x^W`. The Koszul complex is exact in the fine degrees that are not
  squarefree.
-/

@[expose] public section

open Finset MvPolynomial PreAbstractSimplicialComplex TopComb.SetChain

namespace TopComb.FaceRing

variable {ι : Type*}

/-- The faces of `K` contained in `W`, with the empty set. This is `TopComb.Leray.induced` for the
set `augFaces K`. -/
def restrictFaces (K : PreAbstractSimplicialComplex ι) (W : Finset ι) : Set (Finset ι) :=
  {ρ | ρ ∈ augFaces K ∧ ρ ⊆ W}

theorem restrictFaces_down {K : PreAbstractSimplicialComplex ι} {W : Finset ι} :
    ∀ s ∈ restrictFaces K W, ∀ t ⊆ s, t ∈ restrictFaces K W :=
  fun s hs t hts => ⟨augFaces_down s hs.1 t hts, hts.trans hs.2⟩

variable [LinearOrder ι] {k : Type*} [Field k]

/-! ### Signs -/

section Signs

variable (k) in
/-- The product of the signs of the elements of `ρ` in `W`. -/
def coSign (W ρ : Finset ι) : k := ∏ v ∈ ρ, shiftSign k W v

theorem coSign_mul_self (W ρ : Finset ι) : coSign k W ρ * coSign k W ρ = 1 := by
  rw [coSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => shiftSign_sq W v

theorem sgn_insert_self (τ : Finset ι) (v : ι) : sgn k (insert v τ) v = sgn k τ v := by
  rw [sgn, sgn, pos, pos, Finset.filter_insert, ite_eq_right (lt_irrefl v)]

theorem sgn_insert_mul_coSign {τ ρ : Finset ι} (h : Disjoint τ ρ) {v : ι} (hv : v ∈ ρ) :
    sgn k (insert v τ) v * coSign k (τ ∪ ρ) (ρ.erase v) = coSign k (τ ∪ ρ) ρ * sgn k ρ v := by
  have h1 : coSign k (τ ∪ ρ) ρ = shiftSign k (τ ∪ ρ) v * coSign k (τ ∪ ρ) (ρ.erase v) :=
    (Finset.mul_prod_erase ρ _ hv).symm
  have h2 : shiftSign k (τ ∪ ρ) v = sgn k τ v * sgn k ρ v := sgn_union h v
  rw [h1, h2, sgn_insert_self]
  linear_combination (-(sgn k τ v * coSign k (τ ∪ ρ) (ρ.erase v))) * sgn_sq k ρ v

end Signs

/-! ### Exponents -/

section Exponents

theorem tsub_single_add_faceExp {m : ι →₀ ℕ} {τ : Finset ι} {v : ι} (hv : v ∈ m.support \ τ) :
    m - Finsupp.single v 1 + faceExp (insert v τ) = m + faceExp τ := by
  obtain ⟨hvm, hvτ⟩ := Finset.mem_sdiff.mp hv
  have hvm' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm)
  ext w
  rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.add_apply, faceExp_apply, faceExp_apply,
    Finsupp.single_apply]
  by_cases h : v = w
  · subst h
    simp [hvτ]
    omega
  · simp [h, Ne.symm h]

theorem faceExp_tsub_single {ρ : Finset ι} {v : ι} (hv : v ∈ ρ) :
    faceExp ρ - Finsupp.single v 1 = faceExp (ρ.erase v) := by
  rw [← faceExp_erase_add hv, add_tsub_cancel_right]

/-- In squarefree fine degrees the exponent is that of a set disjoint from `τ`. -/
theorem eq_faceExp_of_le_one {m : ι →₀ ℕ} {τ : Finset ι} (h : ∀ v, (m + faceExp τ) v ≤ 1) :
    m = faceExp m.support ∧ Disjoint τ m.support ∧ (m + faceExp τ).support = τ ∪ m.support := by
  have h' : ∀ v, m v + (if v ∈ τ then 1 else 0) ≤ 1 := fun v => by
    rw [← faceExp_apply, ← Finsupp.add_apply]
    exact h v
  refine ⟨Finsupp.ext fun v => ?_, Finset.disjoint_left.mpr fun v hv hvm => ?_, ?_⟩
  · have := h' v
    rw [faceExp_apply]
    split_ifs with hv
    · have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      omega
    · exact Finsupp.notMem_support_iff.mp hv
  · have h1 := h' v
    rw [ite_eq_left hv] at h1
    exact Finsupp.mem_support_iff.mp hvm (by omega)
  · ext v
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, faceExp_apply, Finset.mem_union,
      Finsupp.mem_support_iff]
    split_ifs with hv <;> simp [hv]

/-- The coboundary in a squarefree fine degree. -/
theorem sum_sgn_insert_mul_coSign {m : ι →₀ ℕ} {τ : Finset ι} (h : ∀ v, (m + faceExp τ) v ≤ 1)
    (b : Finset ι → k) :
    ∑ v ∈ m.support \ τ, sgn k (insert v τ) v * (coSign k (m + faceExp τ).support
      (m - Finsupp.single v 1).support * b (m - Finsupp.single v 1).support) =
      coSign k (m + faceExp τ).support m.support * cobdry k k k b m.support := by
  obtain ⟨hm, hdis, hW⟩ := eq_faceExp_of_le_one h
  rw [hW, Finset.sdiff_eq_self_of_disjoint hdis.symm, cobdry_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h1 : (m - Finsupp.single v 1).support = m.support.erase v := by
    conv_lhs => rw [hm, faceExp_tsub_single hv, support_faceExp]
  rw [h1, ← mul_assoc, sgn_insert_mul_coSign hdis hv, smul_eq_mul, mul_assoc]

/-- A choice of a variable whose square divides the monomial `x^a`, if there is one. -/
theorem exists_doubleVertex (ι : Type*) :
    ∃ ν : (ι →₀ ℕ) → Option ι, (∀ a, ν a = none → ∀ v, a v ≤ 1) ∧
      ∀ a w, ν a = some w → 2 ≤ a w := by
  classical
  refine ⟨fun a => if h : ∃ v, 2 ≤ a v then some h.choose else none, fun a ha v => ?_,
    fun a w ha => ?_⟩
  · dsimp only at ha
    split_ifs at ha with h
    push Not at h
    exact Nat.lt_succ_iff.mp (h v)
  · dsimp only at ha
    split_ifs at ha with h
    exact Option.some.inj ha ▸ h.choose_spec

theorem finite_setOf_le_one [Finite ι] : {m : ι →₀ ℕ | ∀ v, m v ≤ 1}.Finite := by
  have := Fintype.ofFinite ι
  refine (Set.finite_Icc (0 : ι →₀ ℕ) (faceExp Finset.univ)).subset fun m hm => ⟨zero_le, ?_⟩
  exact fun v => by simpa [faceExp_apply] using hm v

end Exponents

variable [Fintype ι] {K : PreAbstractSimplicialComplex ι}

/-! ### The cochains of the squarefree fine degrees -/

/-- The cochain on the faces contained in `W` that consists of the coefficients of the Koszul chain
`f` in the fine degree `x^W`: up to a sign, its value at `ρ` is the coefficient of `x^ρ` in
`f(W \ ρ)`. -/
noncomputable def fineCochain (f : Finset ι → K.StanleyReisnerRing k) (W ρ : Finset ι) : k :=
  coSign k W ρ * faceCoeff K (faceExp ρ) (f (W \ ρ))

/-- The differential of the Koszul complex is the coboundary in the fine degree `x^W`. -/
theorem fineCochain_koszulBoundary (f : Finset ι → K.StanleyReisnerRing k) {W ρ : Finset ι}
    (hρ : ρ ∈ restrictFaces K W) :
    fineCochain (koszulBoundary (X : ι → MvPolynomial ι k) _ f) W ρ =
      cobdry k k k (fineCochain f W) ρ := by
  have hdis : Disjoint (W \ ρ) ρ := Finset.sdiff_disjoint
  have hW : W \ ρ ∪ ρ = W := Finset.sdiff_union_of_subset hρ.2
  rw [fineCochain, faceCoeff_koszulBoundary f _ (by rw [support_faceExp]; exact hρ.1),
    support_faceExp, Finset.sdiff_eq_self_of_disjoint hdis.symm, cobdry_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h1 := sgn_insert_mul_coSign (k := k) hdis hv
  rw [hW] at h1
  have h2 : insert v (W \ ρ) = W \ ρ.erase v := (Finset.sdiff_erase (hρ.2 hv)).symm
  rw [faceExp_tsub_single hv, fineCochain, smul_eq_mul, ← h2]
  linear_combination (-(coSign k W ρ * sgn k (insert v (W \ ρ)) v *
      faceCoeff K (faceExp (ρ.erase v)) (f (insert v (W \ ρ))))) *
        coSign_mul_self (k := k) W (ρ.erase v)
    + (coSign k W ρ * coSign k W (ρ.erase v) *
      faceCoeff K (faceExp (ρ.erase v)) (f (insert v (W \ ρ)))) * h1
    + (sgn k ρ v * coSign k W (ρ.erase v) *
      faceCoeff K (faceExp (ρ.erase v)) (f (insert v (W \ ρ)))) * coSign_mul_self (k := k) W ρ

omit [LinearOrder ι] [Fintype ι] in
theorem linearCombination_congr_of_supp {S : Set (Finset ι)} {j : ℕ} {c c' : Finset ι → k}
    (h : ∀ ρ ∈ S, ρ.card = j → c ρ = c' ρ) {z : Finset ι →₀ k}
    (hz : z ∈ Finsupp.supported k k (faces S j)) :
    Finsupp.linearCombination k c z = Finsupp.linearCombination k c' z := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨h1, h2⟩ := (supp_iff k).mp hz ρ (Finsupp.mem_support_iff.mp hρ)
  dsimp only
  rw [h ρ h1 h2]

omit [LinearOrder ι] [Fintype ι] in
/-- Koszul chains with prescribed coefficients. -/
theorem exists_koszulChain (j : ℕ) (φ : Finset ι → (ι →₀ ℕ) → k)
    (hφ : ∀ σ, (Function.support (φ σ)).Finite) (hj : ∀ σ, σ.card ≠ j → φ σ = 0) :
    ∃ f ∈ koszulChains (MvPolynomial ι k) (K.StanleyReisnerRing k) j,
      ∀ σ, ∀ m : ι →₀ ℕ, m.support ∈ augFaces K → faceCoeff K m (f σ) = φ σ m := by
  choose f hf using fun σ => exists_faceCoeff_eq (K := K) (φ σ) (hφ σ)
  refine ⟨f, fun σ hσ => eq_of_forall_faceCoeff fun m hm => ?_, hf⟩
  rw [hf σ m hm, hj σ hσ, map_zero]
  rfl

/-! ### Exactness -/

/-- A Koszul cycle of degree `i` is a boundary if its cochains in the squarefree fine degrees are
coboundaries. -/
theorem mem_koszulBoundaries_of_fineCochain {i : ℕ} {f : Finset ι → K.StanleyReisnerRing k}
    (hf : f ∈ koszulCycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i)
    {b : Finset ι → Finset ι → k}
    (hb : ∀ W : Finset ι, i ≤ W.card → ∀ ρ ∈ restrictFaces K W, ρ.card = W.card - i →
      fineCochain f W ρ = cobdry k k k (b W) ρ) :
    f ∈ koszulBoundaries (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i := by
  obtain ⟨hfi, hf0⟩ := hf
  obtain ⟨ν, hν0, hν⟩ := exists_doubleVertex ι
  -- The coefficients of the primitive.
  let φ : Finset ι → (ι →₀ ℕ) → k := fun σ m => if σ.card = i + 1 then
    (ν (m + faceExp σ)).elim
      (coSign k (m + faceExp σ).support m.support * b (m + faceExp σ).support m.support)
      (fun w => if w ∈ σ then sgn k σ w * faceCoeff K (m + Finsupp.single w 1) (f (σ.erase w))
        else 0) else 0
  have hφfin : ∀ σ, (Function.support (φ σ)).Finite := by
    intro σ
    refine Set.Finite.subset (finite_setOf_le_one.union (Set.finite_iUnion fun w : ι =>
      (finite_support_faceCoeff (f (σ.erase w))).preimage
        (add_left_injective (Finsupp.single w 1)).injOn)) fun m hm => ?_
    rw [Function.mem_support] at hm
    simp only [φ] at hm
    rcases hw : ν (m + faceExp σ) with _ | w
    · refine Or.inl fun v => ?_
      have := hν0 _ hw v
      rw [Finsupp.add_apply] at this
      omega
    · refine Or.inr (Set.mem_iUnion.mpr ⟨w, ?_⟩)
      rw [hw, Option.elim_some] at hm
      have h1 : faceCoeff K (m + Finsupp.single w 1) (f (σ.erase w)) ≠ 0 := by
        intro h0
        rw [h0, mul_zero, ite_self, ite_self] at hm
        exact hm rfl
      refine ⟨by_contra fun h0 => h1 ?_, h1⟩
      rw [faceCoeff_of_notMem h0]
      rfl
  obtain ⟨g, hg, hgφ⟩ := exists_koszulChain (K := K) (i + 1) φ hφfin fun σ hσ =>
    funext fun m => ite_eq_right hσ
  refine ⟨g, hg, funext fun τ => ?_⟩
  by_cases hτ : τ.card = i
  swap
  · rw [hfi τ hτ, koszulBoundary_apply]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [hg _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hv)]; omega), smul_zero]
  refine eq_of_forall_faceCoeff fun m hm => ?_
  rw [faceCoeff_koszulBoundary g τ hm]
  have hterm : ∀ v ∈ m.support \ τ, faceCoeff K (m - Finsupp.single v 1) (g (insert v τ)) =
      (ν (m + faceExp τ)).elim
        (coSign k (m + faceExp τ).support (m - Finsupp.single v 1).support *
          b (m + faceExp τ).support (m - Finsupp.single v 1).support)
        (fun w => if w ∈ insert v τ then sgn k (insert v τ) w *
          faceCoeff K (m - Finsupp.single v 1 + Finsupp.single w 1) (f ((insert v τ).erase w))
            else 0) := by
    intro v hv
    rw [hgφ _ _ (support_tsub_single_mem hm v)]
    simp only [φ]
    rw [ite_eq_left (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, hτ]),
      tsub_single_add_faceExp hv]
  rw [Finset.sum_congr rfl fun v hv => by rw [hterm v hv]]
  rcases hw : ν (m + faceExp τ) with _ | w
  · -- The squarefree fine degrees.
    have hsq := hν0 _ hw
    simp only [Option.elim_none]
    rw [sum_sgn_insert_mul_coSign hsq]
    obtain ⟨hmρ, hdis, hW⟩ := eq_faceExp_of_le_one hsq
    have hcard : (m + faceExp τ).support.card = i + m.support.card := by
      rw [hW, Finset.card_union_of_disjoint hdis, hτ]
    rw [← hb _ (by omega) m.support ⟨hm, by rw [hW]; exact Finset.subset_union_right⟩ (by omega),
      fineCochain, ← mul_assoc, coSign_mul_self, one_mul, ← hmρ, hW,
      Finset.union_sdiff_cancel_right hdis]
  · -- The other fine degrees.
    have h2 := hν _ _ hw
    rw [Finsupp.add_apply, faceExp_apply] at h2
    simp only [Option.elim_some]
    by_cases hwτ : w ∈ τ
    · rw [ite_eq_left hwτ] at h2
      have hwm : w ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
      have hsupp : (m + Finsupp.single w 1).support = m.support := by
        ext v
        rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.single_apply]
        split_ifs with h
        · subst h
          omega
        · simp
      -- The cycle condition at `τ \ w`.
      have h0 := congrArg (faceCoeff K (m + Finsupp.single w 1)) (congrFun hf0 (τ.erase w))
      rw [faceCoeff_koszulBoundary f _ (by rwa [hsupp]), hsupp, Pi.zero_apply, map_zero,
        Finset.sdiff_erase hwm, Finset.sum_insert (fun h => (Finset.mem_sdiff.mp h).2 hwτ),
        Finset.insert_erase hwτ, add_tsub_cancel_right] at h0
      have h3 : ∀ v ∈ m.support \ τ, sgn k (insert v τ) v * (if w ∈ insert v τ then
          sgn k (insert v τ) w * faceCoeff K (m - Finsupp.single v 1 + Finsupp.single w 1)
            (f ((insert v τ).erase w)) else 0) =
          -sgn k τ w * (sgn k (insert v (τ.erase w)) v *
            faceCoeff K (m + Finsupp.single w 1 - Finsupp.single v 1)
              (f (insert v (τ.erase w)))) := by
        intro v hv
        obtain ⟨hvm, hvτ⟩ := Finset.mem_sdiff.mp hv
        have hvw : v ≠ w := fun h => hvτ (h ▸ hwτ)
        have h4 : (insert v τ).erase w = insert v (τ.erase w) :=
          Finset.erase_insert_of_ne hvw
        have h5 : m - Finsupp.single v 1 + Finsupp.single w 1 =
            m + Finsupp.single w 1 - Finsupp.single v 1 :=
          (tsub_add_eq_add_tsub (Finsupp.single_le_iff.mpr
            (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvm))))
        have h6 := sgn_mul_sgn_erase k (Finset.mem_insert_of_mem hwτ)
          (Finset.mem_insert_self v τ) hvw.symm
        rw [Finset.erase_insert hvτ, h4] at h6
        rw [ite_eq_left (Finset.mem_insert_of_mem hwτ), h4, h5]
        have h7 : sgn k (insert v τ) v * sgn k (insert v τ) w =
            -sgn k τ w * sgn k (insert v (τ.erase w)) v := by
          linear_combination (sgn k (insert v τ) v * sgn k (insert v (τ.erase w)) v) * h6
            - (sgn k (insert v τ) v * sgn k (insert v τ) w) *
              sgn_sq k (insert v (τ.erase w)) v
            - (sgn k τ w * sgn k (insert v (τ.erase w)) v) * sgn_sq k (insert v τ) v
        rw [← mul_assoc, h7, mul_assoc]
      rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, eq_neg_of_add_eq_zero_right h0]
      linear_combination (faceCoeff K m (f τ)) * sgn_sq k τ w
    · rw [ite_eq_right hwτ] at h2
      have hwm : w ∈ m.support \ τ :=
        Finset.mem_sdiff.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), hwτ⟩
      rw [Finset.sum_eq_single_of_mem w hwm fun v _ hvw => ?_]
      · rw [ite_eq_left (Finset.mem_insert_self w τ), ← mul_assoc, sgn_sq, one_mul,
          Finset.erase_insert hwτ, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))]
      · rw [ite_eq_right fun h => (Finset.mem_insert.mp h).elim (fun h => hvw h.symm) hwτ, mul_zero]

/-- Every family of cocycles in the squarefree fine degrees comes from a Koszul cycle. -/
theorem exists_koszulCycle_of_cocycles (i : ℕ) (c : Finset ι → Finset ι → k)
    (hc : ∀ W : Finset ι, i ≤ W.card → ∀ ρ ∈ restrictFaces K W, ρ.card = W.card - i + 1 →
      cobdry k k k (c W) ρ = 0) :
    ∃ f ∈ koszulCycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i,
      ∀ W : Finset ι, i ≤ W.card → ∀ ρ ∈ restrictFaces K W, ρ.card = W.card - i →
        fineCochain f W ρ = c W ρ := by
  classical
  let φ : Finset ι → (ι →₀ ℕ) → k := fun σ m =>
    if σ.card = i ∧ ∀ v, (m + faceExp σ) v ≤ 1 then
      coSign k (m + faceExp σ).support m.support * c (m + faceExp σ).support m.support else 0
  have hφfin : ∀ σ, (Function.support (φ σ)).Finite := by
    intro σ
    refine finite_setOf_le_one.subset fun m hm v => ?_
    by_contra! hcon
    refine hm (ite_eq_right fun h => ?_)
    have := h.2 v
    rw [Finsupp.add_apply] at this
    omega
  obtain ⟨f, hf, hfφ⟩ := exists_koszulChain (K := K) i φ hφfin fun σ hσ =>
    funext fun m => ite_eq_right fun h => hσ h.1
  refine ⟨f, ⟨hf, funext fun τ => eq_of_forall_faceCoeff fun m hm => ?_⟩, fun W hW ρ hρ hcard => ?_⟩
  · rw [faceCoeff_koszulBoundary f τ hm, Pi.zero_apply, map_zero]
    by_cases h : τ.card + 1 = i ∧ ∀ v, (m + faceExp τ) v ≤ 1
    · obtain ⟨hτ, hsq⟩ := h
      rw [Finset.sum_congr rfl fun v hv => by
        rw [hfφ _ _ (support_tsub_single_mem hm v), show φ (insert v τ) (m - Finsupp.single v 1) =
          coSign k (m + faceExp τ).support (m - Finsupp.single v 1).support *
            c (m + faceExp τ).support (m - Finsupp.single v 1).support by
          simp only [φ]
          rw [tsub_single_add_faceExp hv, ite_eq_left ⟨by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, hτ], hsq⟩]]]
      rw [sum_sgn_insert_mul_coSign hsq]
      obtain ⟨-, hdis, hW⟩ := eq_faceExp_of_le_one hsq
      have hcard : (m + faceExp τ).support.card = τ.card + m.support.card := by
        rw [hW, Finset.card_union_of_disjoint hdis]
      by_cases h0 : m.support = ∅
      · rw [h0, cobdry_apply, Finset.sum_empty, mul_zero]
      · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        rw [hc _ (by omega) m.support ⟨hm, by rw [hW]; exact Finset.subset_union_right⟩ (by omega),
          mul_zero]
    · refine Finset.sum_eq_zero fun v hv => ?_
      have h1 : φ (insert v τ) (m - Finsupp.single v 1) = 0 := by
        refine ite_eq_right fun h' => h ?_
        rw [tsub_single_add_faceExp hv,
          Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at h'
        exact h'
      rw [hfφ _ _ (support_tsub_single_mem hm v), h1, mul_zero]
  · have h1 : faceExp ρ + faceExp (W \ ρ) = faceExp W := by
      ext v
      rw [Finsupp.add_apply, faceExp_apply, faceExp_apply, faceExp_apply]
      by_cases hv : v ∈ ρ
      · simp [hv, hρ.2 hv]
      · simp [hv]
    have h2 : φ (W \ ρ) (faceExp ρ) = coSign k W ρ * c W ρ := by
      simp only [φ]
      rw [h1, support_faceExp, support_faceExp, ite_eq_left ⟨by
        rw [Finset.card_sdiff_of_subset hρ.2, hcard]; omega, fun v => by
        rw [faceExp_apply]; split_ifs <;> omega⟩]
    rw [fineCochain, hfφ _ _ (by rw [support_faceExp]; exact hρ.1), h2, ← mul_assoc,
      coSign_mul_self, one_mul]

/-! ### Hochster's formula -/

/-- The functional on the homology of the faces contained in `W` that is given by a Koszul cycle. -/
noncomputable def fineFunctional {i : ℕ}
    (f : koszulCycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) (W : Finset ι) (j : ℕ) :
    Module.Dual k (homologyOfCard k (restrictFaces K W) j) :=
  ((boundariesOfCard k (restrictFaces K W) j).liftQ
    (Finsupp.linearCombination k (fineCochain f.1 W)) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [LinearMap.mem_ker, ← linearCombination_cobdry (A := k),
        linearCombination_congr_of_supp (c' := fun _ => 0) (fun ρ hρ _ => ?_) hy]
      · rw [Finsupp.linearCombination_apply]
        simp
      · rw [← fineCochain_koszulBoundary f.1 hρ, show koszulBoundary _ _ f.1 = 0 from f.2.2,
          fineCochain, Pi.zero_apply, map_zero, mul_zero])).comp (Submodule.subtype _)

theorem fineFunctional_apply {i : ℕ}
    (f : koszulCycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) (W : Finset ι) (j : ℕ)
    (z : cyclesOfCard k (restrictFaces K W) j) :
    fineFunctional f W j ((boundariesOfCard k (restrictFaces K W) j).mkQ.submoduleMap _ z) =
      Finsupp.linearCombination k (fineCochain f.1 W) z := rfl

omit [Fintype ι] in
theorem finite_homologyOfCard [Finite ι] (S : Set (Finset ι)) (j : ℕ) :
    Module.Finite k (homologyOfCard k S j) :=
  Module.Finite.of_injective (Submodule.subtype _) (Submodule.injective_subtype _)

omit [Fintype ι] in
theorem dual_homologyOfCard_ext {S : Set (Finset ι)} {j : ℕ}
    {φ ψ : Module.Dual k (homologyOfCard k S j)}
    (h : ∀ z : cyclesOfCard k S j, φ ((boundariesOfCard k S j).mkQ.submoduleMap _ z) =
      ψ ((boundariesOfCard k S j).mkQ.submoduleMap _ z)) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := LinearMap.submoduleMap_surjective _ _ x
  exact h z

variable (k K) in
/-- The map from the Koszul cycles of degree `i` to the dual spaces of the reduced homology of the
induced subcomplexes. -/
noncomputable def fineFunctionals (i : ℕ) :
    koszulCycles (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i →ₗ[k]
      ((W : {W : Finset ι // i ≤ W.card}) →
        Module.Dual k (homologyOfCard k (restrictFaces K W.1) (W.1.card - i))) where
  toFun f W := fineFunctional f W.1 (W.1.card - i)
  map_add' f g := funext fun W => dual_homologyOfCard_ext fun z => by
    have h1 : fineCochain (f + g).1 W.1 = fineCochain f.1 W.1 + fineCochain g.1 W.1 := by
      funext ρ
      change _ * faceCoeff K _ (f.1 _ + g.1 _) = _ * _ + _ * _
      rw [map_add, mul_add]
    rw [Pi.add_apply, LinearMap.add_apply, fineFunctional_apply, fineFunctional_apply,
      fineFunctional_apply, h1, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, ← Finsupp.sum_add]
    simp only [Pi.add_apply, smul_add]
  map_smul' a f := funext fun W => dual_homologyOfCard_ext fun z => by
    have h1 : fineCochain (a • f).1 W.1 = a • fineCochain f.1 W.1 := by
      funext ρ
      change _ * faceCoeff K _ (a • f.1 _) = a * (_ * _)
      rw [map_smul, smul_eq_mul, mul_left_comm]
    rw [Pi.smul_apply, LinearMap.smul_apply, fineFunctional_apply, fineFunctional_apply, h1,
      Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, RingHom.id_apply,
      Finsupp.smul_sum]
    simp only [Pi.smul_apply, smul_comm a]

theorem fineFunctionals_surjective (i : ℕ) : Function.Surjective (fineFunctionals k K i) := by
  intro φ
  have h : ∀ W : Finset ι, ∃ c : Finset ι → k, ∀ hW : i ≤ W.card,
      (∀ ρ ∈ restrictFaces K W, ρ.card = W.card - i + 1 → cobdry k k k c ρ = 0) ∧
      ∀ z : cyclesOfCard k (restrictFaces K W) (W.card - i), Finsupp.linearCombination k c z =
        φ ⟨W, hW⟩ ((boundariesOfCard k (restrictFaces K W) (W.card - i)).mkQ.submoduleMap _ z) := by
    intro W
    by_cases hW : i ≤ W.card
    · obtain ⟨c, h1, h2⟩ := exists_cochain_of_functional (φ ⟨W, hW⟩)
      exact ⟨c, fun _ => ⟨fun ρ hρ hc => h1 ρ hρ hc fun v _ =>
        restrictFaces_down ρ hρ _ (Finset.erase_subset v ρ), h2⟩⟩
    · exact ⟨0, fun h => absurd h hW⟩
  choose c hc using h
  obtain ⟨f, hf, hfc⟩ := exists_koszulCycle_of_cocycles (K := K) i c fun W hW => (hc W hW).1
  refine ⟨⟨f, hf⟩, funext fun W => dual_homologyOfCard_ext fun z => ?_⟩
  exact (fineFunctional_apply _ _ _ z).trans
    ((linearCombination_congr_of_supp (hfc W.1 W.2) z.2.1).trans ((hc W.1 W.2).2 z))

theorem ker_fineFunctionals (i : ℕ) : LinearMap.ker (fineFunctionals k K i) =
    ((koszulBoundaries (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i).submoduleOf
      (koszulCycles X _ i)).restrictScalars k := by
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Submodule.submoduleOf, Submodule.mem_comap]
  constructor
  · intro h
    have h1 : ∀ W : Finset ι, ∃ b : Finset ι → k, i ≤ W.card → ∀ ρ ∈ restrictFaces K W,
        ρ.card = W.card - i → fineCochain f.1 W ρ = cobdry k k k b ρ := by
      intro W
      by_cases hW : i ≤ W.card
      · obtain ⟨b, hb⟩ := exists_cobdry_eq_of_forall_cycle (S := restrictFaces K W)
          (j := W.card - i) (c := fineCochain f.1 W) fun z hz => by
            have := LinearMap.congr_fun (congrFun h ⟨W, hW⟩)
              ((boundariesOfCard k (restrictFaces K W) (W.card - i)).mkQ.submoduleMap _ ⟨z, hz⟩)
            exact this
        exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h => absurd h hW⟩
    choose b hb using h1
    exact mem_koszulBoundaries_of_fineCochain f.2 hb
  · rintro ⟨g, -, hg⟩
    refine funext fun W => dual_homologyOfCard_ext fun z => ?_
    refine (fineFunctional_apply f W.1 _ z).trans ?_
    have h1 : f.1 = koszulBoundary (X : ι → MvPolynomial ι k) _ g := hg.symm
    rw [h1, linearCombination_congr_of_supp (fun ρ hρ _ => fineCochain_koszulBoundary g hρ) z.2.1,
      linearCombination_cobdry, show bd k z.1 = 0 from z.2.2, map_zero]
    rfl

variable (k K) in
/-- **Hochster's formula as an isomorphism.** The Koszul homology of the face ring in degree `i` is
the product, over the sets `W` of at least `i` vertices, of the dual spaces of the reduced homology of
the faces contained in `W` on the chains with `|W| - i` vertices. -/
noncomputable def koszulHomologyEquiv (i : ℕ) :
    koszulHomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i ≃ₗ[k]
      ((W : {W : Finset ι // i ≤ W.card}) →
        Module.Dual k (homologyOfCard k (restrictFaces K W.1) (W.1.card - i))) :=
  ((Submodule.Quotient.restrictScalarsEquiv k _).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_fineFunctionals i).symm)).trans
      ((fineFunctionals k K i).quotKerEquivOfSurjective (fineFunctionals_surjective i))

variable (k K) in
/-- **Hochster's formula** (M. Hochster, 1977). The dimension of the Koszul homology of the face ring
in degree `i`, that is, of `Tor_i(k[K], k)` over the polynomial ring, is the sum over the sets `W` of
at least `i` vertices of the dimensions of the reduced homology of the subcomplex of the faces
contained in `W` on the chains with `|W| - i` vertices, that is, in degree `|W| - i - 1`. -/
theorem finrank_koszulHomology (i : ℕ) :
    Module.finrank k (koszulHomology (X : ι → MvPolynomial ι k) (K.StanleyReisnerRing k) i) =
      ∑ W : Finset ι with i ≤ W.card,
        Module.finrank k (homologyOfCard k (restrictFaces K W) (W.card - i)) := by
  have : ∀ W : {W : Finset ι // i ≤ W.card}, Module.Finite k
      (Module.Dual k (homologyOfCard k (restrictFaces K W.1) (W.1.card - i))) := fun W => by
    have := finite_homologyOfCard (k := k) (restrictFaces K W.1) (W.1.card - i)
    exact Module.finite_dual_iff k |>.mpr this
  rw [(koszulHomologyEquiv k K i).finrank_eq, Module.finrank_pi_fintype]
  simp only [Subspace.dual_finrank_eq]
  exact (Finset.sum_subtype _ (fun W => by simp) fun W : Finset ι =>
    Module.finrank k (homologyOfCard k (restrictFaces K W) (W.card - i))).symm

end TopComb.FaceRing
