module

public import AdmissiblePrescribable.Prime.DomainJoin
public import AdmissiblePrescribable.Spaces.Deleted
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

@[expose] public section

/-!
# The symmetric multiple chessboard complex as a simplicial complex (paper, Def. 2.2, Thm. 8.4)

`Σ_{N+1,r}^{e₁+1,…,e_r+1}` [paper, Def. 2.2]: the vertices are the squares `⟨v, i⟩` of a board
with `N + 1` rows `v` and `r` columns `i`. The faces are the nonempty sets of squares with at most
one square in each row such that, up to a permutation of the columns, column `i` contains at most
`eᵢ + 1` squares. It is a subcomplex of the indexed join `joinCx r N = [r]^{*(N+1)}`.

* `colCount`, `sigmaCx`, `mem_sigmaCx`; the column permutations act simplicially;
* `sigmaToSet : |sigmaCx r N e| → SigmaSet r N e`, `ι(x)_{i,v} = x_{(v,i)}`: continuous and
  `𝔖_r`-equivariant (the realization of `sigmaCx r N e` is the concrete space `SigmaSet r N e`;
  only this direction is needed);
* the `𝔖_r`-action on the subtype `SigmaSet r N e` by `tupAct`;
* purity: faces have at most `∑ (eᵢ + 1)` vertices, and if `∑ (eᵢ + 1) ≤ N + 1` every face extends
  to one with exactly `k` vertices for any `k ≤ ∑ (eᵢ + 1)` (`exists_superset_card_eq`), so
  `sigmaCx r N e` is pure of dimension `∑ (eᵢ + 1) - 1` (`isPure_sigmaCx`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N : ℕ}

/-- The number of squares of `σ` in column `i`. -/
def colCount (σ : Finset (Σ _ : Fin (N + 1), Fin r)) (i : Fin r) : ℕ :=
  #(σ.filter fun w => w.2 = i)

/-- Column counts are monotone in the face. -/
theorem colCount_mono {σ τ : Finset (Σ _ : Fin (N + 1), Fin r)} (h : σ ⊆ τ) :
    colCount σ ≤ colCount τ :=
  fun _ => card_le_card (filter_subset_filter _ h)

/-- The number of squares is the sum of the column counts. -/
theorem card_eq_sum_colCount (σ : Finset (Σ _ : Fin (N + 1), Fin r)) :
    #σ = ∑ i, colCount σ i :=
  card_eq_sum_card_fiberwise (f := Sigma.snd) (s := σ) (t := univ)
    fun _ _ => mem_coe.2 (mem_univ _)

/-- Adding a square `w ∉ σ` raises the count of its column `w.2` by one. -/
theorem colCount_insert {σ : Finset (Σ _ : Fin (N + 1), Fin r)} {w : Σ _ : Fin (N + 1), Fin r}
    (hw : w ∉ σ) (j : Fin r) :
    colCount (insert w σ) j = colCount σ j + if w.2 = j then 1 else 0 := by
  unfold colCount
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem fun h' => hw (mem_filter.1 h').1]
  · rfl

/-- **The symmetric multiple chessboard complex** `Σ_{N+1,r}^{e₁+1,…,e_r+1}` [paper, Def. 2.2]:
faces of the indexed join `[r]^{*(N+1)}` (at most one square per row) whose column counts fit
`e + 1` up to a permutation of the columns. -/
def sigmaCx (r N : ℕ) (e : Fin r → ℕ) : AbstractSimplicialComplex (Σ _ : Fin (N + 1), Fin r) where
  faces := {σ | σ ∈ joinCx r N ∧ Fits (colCount σ) e}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hfit⟩
    refine ⟨(joinCx r N).isRelLowerSet_faces hσ |>.1, fun τ hτσ hτne => ⟨?_, ?_⟩⟩
    · exact ((joinCx r N).isRelLowerSet_faces hσ).2 hτσ hτne
    · exact hfit.mono (colCount_mono hτσ) le_rfl
  singleton_mem w := by
    refine ⟨(joinCx r N).singleton_mem w, 1, fun i => ?_⟩
    calc colCount {w} i ≤ #({w} : Finset (Σ _ : Fin (N + 1), Fin r)) :=
          card_le_card (filter_subset _ _)
      _ = 1 := card_singleton w
      _ ≤ e ((1 : Equiv.Perm (Fin r)) i) + 1 := Nat.le_add_left _ _

theorem mem_sigmaCx {e : Fin r → ℕ} {σ : Finset (Σ _ : Fin (N + 1), Fin r)} :
    σ ∈ sigmaCx r N e ↔ σ ∈ joinCx r N ∧ Fits (colCount σ) e :=
  Iff.rfl

/-- A group acting on the columns acts simplicially on `Σ`. -/
instance sigmaCx_isSimplicialAction {e : Fin r → ℕ} {G : Type*} [Group G] [MulAction G (Fin r)] :
    (sigmaCx r N e).IsSimplicialAction G := by
  refine ⟨fun g σ hσ => ⟨(joinCx_isSimplicialAction (G := G)).smul_mem g hσ.1, ?_⟩⟩
  have hcol : colCount (σ.map ⟨(g • ·), MulAction.injective g⟩) =
      tupAct (MulAction.toPerm g) (colCount σ) := by
    funext i
    simp only [colCount, tupAct_apply, filter_map, card_map]
    congr 1
    refine filter_congr fun w _ => ?_
    obtain ⟨v, j⟩ := w
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, Sigma.smul_mk,
      MulAction.toPerm_symm_apply]
    exact ⟨fun h => by rw [← h, inv_smul_smul], fun h => by rw [h, smul_inv_smul]⟩
  rw [hcol]
  exact hσ.2.tupAct_left _

/-- The column permutations act on `|Σ|`. -/
instance sigmaCx_realizationMulAction {e : Fin r → ℕ} :
    MulAction (Equiv.Perm (Fin r)) (sigmaCx r N e).Realization :=
  (sigmaCx r N e).realizationMulAction (Equiv.Perm (Fin r))

instance sigmaCx_continuousConstSMul {e : Fin r → ℕ} :
    ContinuousConstSMul (Equiv.Perm (Fin r)) (sigmaCx r N e).Realization :=
  (sigmaCx r N e).continuousConstSMul_realization (Equiv.Perm (Fin r))

/-- The map `ι : |Σ| → SigmaSet r N e`, `ι(x)_{i,v} = x_{(v,i)}`. -/
def sigmaToSet {e : Fin r → ℕ} (x : (sigmaCx r N e).Realization) : Fin r → Fin (N + 1) → ℝ :=
  fun i v => x.1 ⟨v, i⟩

theorem continuous_sigmaToSet {e : Fin r → ℕ} :
    Continuous (sigmaToSet (r := r) (N := N) (e := e)) := by
  refine continuous_pi fun i => continuous_pi fun v => ?_
  exact (continuous_apply (⟨v, i⟩ : Σ _ : Fin (N + 1), Fin r)).comp
    (AbstractSimplicialComplex.continuous_realization_coe _)

theorem sigmaToSet_mem {e : Fin r → ℕ} (x : (sigmaCx r N e).Realization) :
    sigmaToSet x ∈ SigmaSet r N e := by
  have hface := AbstractSimplicialComplex.support_mem _ x
  have hinj := (TauCeti.mem_indexedJoin_iff.1 hface.1).2
  refine ⟨⟨fun i v => AbstractSimplicialComplex.Realization.nonneg _ x _, ?_, ?_⟩, ?_⟩
  · have h := AbstractSimplicialComplex.Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h
    rw [Finset.sum_comm]
    exact h
  · intro i j hij
    rw [disjoint_supp_iff]
    intro v
    by_contra h
    rcases mul_ne_zero_iff.1 h with ⟨hi, hj⟩
    have := hinj (Finsupp.mem_support_iff.2 hi) (Finsupp.mem_support_iff.2 hj) rfl
    exact hij (eq_of_heq (Sigma.mk.inj this).2)
  · refine hface.2.mono (fun i => ?_) le_rfl
    rw [suppCard_apply]
    refine card_le_card_of_injOn (fun v => (⟨v, i⟩ : Σ _ : Fin (N + 1), Fin r))
      (fun v hv => ?_) (fun v _ w _ h => (Sigma.mk.inj h).1)
    rw [mem_coe, mem_supp] at hv
    exact mem_coe.2 (mem_filter.2 ⟨Finsupp.mem_support_iff.2 hv, rfl⟩)

theorem sigmaToSet_smul {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    (x : (sigmaCx r N e).Realization) : sigmaToSet (π • x) = tupAct π (sigmaToSet x) := by
  funext i v
  have hv : (⟨v, i⟩ : Σ _ : Fin (N + 1), Fin r) = π • ⟨v, π⁻¹ • i⟩ := by
    rw [Sigma.smul_mk, smul_inv_smul]
  simp only [sigmaToSet, tupAct_apply]
  rw [AbstractSimplicialComplex.realizationMulAction_smul_val (sigmaCx r N e) π x, hv,
    Finsupp.mapDomain_apply_of_injective (MulAction.injective π)]
  rfl

/-- `𝔖_r` acts on the subtype `SigmaSet r N e` by `tupAct`. -/
instance sigmaSet_mulAction {e : Fin r → ℕ} : MulAction (Equiv.Perm (Fin r)) (SigmaSet r N e) where
  smul π z := ⟨tupAct π z.1, tupAct_mem_SigmaSet π z.2⟩
  one_smul _ := rfl
  mul_smul π σ z := Subtype.ext (tupAct_mul π σ z.1)

theorem sigmaSet_smul_val {e : Fin r → ℕ} (π : Equiv.Perm (Fin r)) (z : SigmaSet r N e) :
    (π • z).1 = tupAct π z.1 :=
  rfl

instance sigmaSet_continuousConstSMul {e : Fin r → ℕ} :
    ContinuousConstSMul (Equiv.Perm (Fin r)) (SigmaSet r N e) :=
  ⟨fun π => ((continuous_tupAct π).comp continuous_subtype_val).subtype_mk _⟩

/-! ### Purity -/

/-- A face of `Σ` has at most `∑ (eᵢ + 1)` vertices. -/
theorem card_le_of_mem_sigmaCx {e : Fin r → ℕ} {σ : Finset (Σ _ : Fin (N + 1), Fin r)}
    (hσ : σ ∈ sigmaCx r N e) : #σ ≤ ∑ i, (e i + 1) := by
  obtain ⟨π, hπ⟩ := hσ.2
  rw [card_eq_sum_colCount, ← Equiv.sum_comp π (fun i => e i + 1)]
  exact sum_le_sum fun i _ => hπ i

/-- Every face of `Σ` extends to a face with `k` vertices, for `#σ ≤ k ≤ min (N + 1) ∑ (eᵢ + 1)`.
-/
theorem exists_superset_card_eq {e : Fin r → ℕ} {σ : Finset (Σ _ : Fin (N + 1), Fin r)}
    (hσ : σ ∈ sigmaCx r N e) {k : ℕ} (hk : #σ ≤ k) (hkN : k ≤ N + 1)
    (hke : k ≤ ∑ i, (e i + 1)) :
    ∃ τ ∈ sigmaCx r N e, σ ⊆ τ ∧ #τ = k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m generalizing σ with
  | zero => exact ⟨σ, hσ, subset_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨π, hπ⟩ := hσ.2
    -- a column with a free slot
    obtain ⟨i, hi⟩ : ∃ i, colCount σ i < e (π i) + 1 := by
      by_contra! h
      have : ∑ i, (e i + 1) ≤ #σ := by
        rw [card_eq_sum_colCount, ← Equiv.sum_comp π (fun i => e i + 1)]
        exact sum_le_sum fun i _ => h i
      omega
    -- an unused row
    have hinj := (TauCeti.mem_indexedJoin_iff.1 hσ.1).2
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card
      (s := σ.image Sigma.fst) (t := univ) (by
        rw [card_image_of_injOn hinj, card_univ, Fintype.card_fin]
        omega)
    have hw : (⟨v, i⟩ : Σ _ : Fin (N + 1), Fin r) ∉ σ := fun h => hv (mem_image_of_mem _ h)
    have hσ' : insert ⟨v, i⟩ σ ∈ sigmaCx r N e := by
      refine ⟨TauCeti.mem_indexedJoin_iff.2 ⟨insert_nonempty _ _, ?_⟩, π, fun j => ?_⟩
      · rw [coe_insert, Set.injOn_insert (by simpa using hw)]
        exact ⟨hinj, fun ⟨w, hw', hfst⟩ => hv (mem_image.2 ⟨w, mem_coe.1 hw', hfst⟩)⟩
      · rw [colCount_insert hw]
        split_ifs with h
        · have h' : i = j := h
          subst h'
          omega
        · simpa using hπ j
    have hcard : #(insert ⟨v, i⟩ σ) = #σ + 1 := card_insert_of_notMem hw
    obtain ⟨τ, hτ, hστ, hτc⟩ := ih hσ' (by omega) (by omega)
    exact ⟨τ, hτ, (subset_insert _ _).trans hστ, by omega⟩

/-- If `∑ (eᵢ + 1) ≤ N + 1`, then `Σ_{N+1,r}^{e+1}` is pure of dimension `∑ (eᵢ + 1) - 1`. -/
theorem isPure_sigmaCx {e : Fin r → ℕ} (hr : 1 ≤ r) (hN : ∑ i, (e i + 1) ≤ N + 1) :
    (sigmaCx r N e).toPreAbstractSimplicialComplex.IsPure (∑ i, (e i + 1) - 1) := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  have hσ' : σ ∈ sigmaCx r N e := hσ
  have hr' : r ≤ ∑ i, (e i + 1) := by
    calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i, (e i + 1) := sum_le_sum fun i _ => Nat.le_add_left _ _
  obtain ⟨τ, hτ, hστ, hτc⟩ :=
    exists_superset_card_eq hσ' (card_le_of_mem_sigmaCx hσ') hN le_rfl
  exact ⟨τ, hτ, hστ, by omega⟩

end AdmissiblePrescribable

end
