module

public import TopComb.MatroidGeometry.FlatLattice
public import TopComb.TutteHomotopy.Ranks
public import Mathlib.Combinatorics.Matroid.Minor.Order

/-!
# The Fano matroid and its dual

* `TopComb.TutteHomotopy.fano`: the Fano matroid on the points `0, …, 6`; its lines are the sets
  `{i, i + 1, i + 3}` modulo 7.
* `TopComb.TutteHomotopy.fano_eRk`, `TopComb.TutteHomotopy.fano_dual_eRk`: the rank functions of the
  Fano matroid and of its dual.
* `TopComb.TutteHomotopy.intervalOrderIsoFlats`: an interval `[P, ⊤]` of a geometric lattice is
  isomorphic to the lattice of flats of a matroid if the rank functions agree.
* `TopComb.TutteHomotopy.nonempty_orderIso_fano_delete`: a criterion for an interval to be
  isomorphic to the lattice of flats of the Fano matroid without one point.

## References

* J. G. Oxley, *Matroid Theory*, second edition, Oxford University Press, 2011.
-/

@[expose] public section

open Set Matroid TopComb.MatroidGeometry

namespace TopComb.TutteHomotopy

/-! ### The Fano matroid -/

/-- The lines of the Fano plane. -/
def fanoLine (i : Fin 7) : Finset (Fin 7) := {i, i + 1, i + 3}

/-- A set of points of the Fano plane is independent if it has at most three elements and is not a
line. -/
def FanoIndep (S : Finset (Fin 7)) : Prop := S.card ≤ 3 ∧ ¬ ∃ i, S = fanoLine i

instance : DecidablePred FanoIndep := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem card_fanoLine (i : Fin 7) : (fanoLine i).card = 3 := by
  revert i
  decide

set_option maxRecDepth 10000 in
theorem fanoLine_unique : ∀ i j x y : Fin 7, x ≠ y → x ∈ fanoLine i → y ∈ fanoLine i →
    x ∈ fanoLine j → y ∈ fanoLine j → i = j := by
  decide

theorem fanoIndep_of_card_le {S : Finset (Fin 7)} (h : S.card ≤ 2) : FanoIndep S :=
  ⟨h.trans (by omega), fun ⟨i, hi⟩ => by rw [hi, card_fanoLine] at h; omega⟩

/-- The Fano matroid, given by its independent sets. -/
def fanoIndepMatroid : IndepMatroid (Fin 7) := IndepMatroid.ofFinset univ FanoIndep (by decide)
  (fun I J hJ hIJ => by
    by_cases h : I = J
    · exact h ▸ hJ
    · exact fanoIndep_of_card_le (by
        have := Finset.card_lt_card (hIJ.ssubset_of_ne h)
        have := hJ.1
        omega))
  (fun I J hI hJ hIJ => by
    by_contra! h
    have hJ₁ := hJ.1
    have key : ∀ e ∈ J, e ∉ I → ∃ i, insert e I = fanoLine i := by
      intro e he heI
      have h₁ := h e he heI
      have h₂ := Finset.card_insert_of_notMem heI
      by_contra h₃
      exact h₁ ⟨by omega, h₃⟩
    obtain ⟨e, he, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card hIJ
    obtain ⟨i, hi⟩ := key e he heI
    have h₂ := Finset.card_insert_of_notMem heI
    rw [hi, card_fanoLine] at h₂
    obtain ⟨x, y, hxy, hI'⟩ := Finset.card_eq_two.1 (show I.card = 2 by omega)
    refine hJ.2 ⟨i, Finset.eq_of_subset_of_card_le (fun f hf => ?_)
      (by rw [card_fanoLine]; omega)⟩
    by_cases hfI : f ∈ I
    · exact hi ▸ Finset.mem_insert_of_mem hfI
    · obtain ⟨j, hj⟩ := key f hf hfI
      have : i = j := fanoLine_unique i j x y hxy (hi ▸ by simp [hI']) (hi ▸ by simp [hI'])
        (hj ▸ by simp [hI']) (hj ▸ by simp [hI'])
      exact this ▸ hj ▸ Finset.mem_insert_self f I)
  (fun _ _ => subset_univ _)

/-- **The Fano matroid** `F₇`. -/
def fano : Matroid (Fin 7) := fanoIndepMatroid.matroid

@[simp] theorem fano_ground : fano.E = univ := rfl

theorem fano_indep_iff {S : Finset (Fin 7)} : fano.Indep S ↔ FanoIndep S := by
  simp only [fano, IndepMatroid.matroid_Indep, fanoIndepMatroid, IndepMatroid.ofFinset_indep]

/-- The rank function of the Fano matroid. -/
def fanoRank (S : Finset (Fin 7)) : ℕ :=
  if S.card ≤ 2 then S.card else if ∃ i, S = fanoLine i then 2 else 3

set_option maxRecDepth 10000 in
theorem exists_fanoIndep : ∀ S : Finset (Fin 7), 3 ≤ S.card → (¬ ∃ i, S = fanoLine i) →
    ∃ x y z : Fin 7, {x, y, z} ⊆ S ∧ FanoIndep {x, y, z} ∧
      ({x, y, z} : Finset (Fin 7)).card = 3 := by
  decide

theorem fano_eRk (S : Finset (Fin 7)) : fano.eRk S = fanoRank S := by
  have ub : fano.eRk S ≤ 3 := by
    refine (eRk_le_iff (n := 3)).2 fun I _ hI => ?_
    obtain ⟨I', rfl⟩ := I.toFinite.exists_finset_coe
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast (fano_indep_iff.1 hI).1
  unfold fanoRank
  split_ifs with h₁ h₂
  · rw [(fano_indep_iff.2 (fanoIndep_of_card_le h₁)).eRk_eq_encard, encard_coe_eq_coe_finsetCard]
  · obtain ⟨i, rfl⟩ := h₂
    refine le_antisymm ?_ ?_
    · refine (eRk_le_iff (n := 2)).2 fun I hIS hI => ?_
      obtain ⟨I', rfl⟩ := I.toFinite.exists_finset_coe
      rw [encard_coe_eq_coe_finsetCard]
      have hlt : I' ⊂ fanoLine i := (Finset.coe_subset.1 hIS).ssubset_of_ne
        fun e => (fano_indep_iff.1 hI).2 ⟨i, e⟩
      have := Finset.card_lt_card hlt
      rw [card_fanoLine] at this
      exact_mod_cast (by omega : I'.card ≤ 2)
    · have h : ({i, i + 1} : Finset (Fin 7)).card = 2 := by clear * -; revert i; decide
      have h' : ({i, i + 1} : Finset (Fin 7)) ⊆ fanoLine i := by clear * -; revert i; decide
      have := fano.eRk_mono (Finset.coe_subset.2 h')
      rwa [(fano_indep_iff.2 (fanoIndep_of_card_le h.le)).eRk_eq_encard,
        encard_coe_eq_coe_finsetCard, h] at this
  · obtain ⟨x, y, z, hS, hT, hc⟩ := exists_fanoIndep S (by omega) h₂
    refine le_antisymm ub ?_
    have := fano.eRk_mono (Finset.coe_subset.2 hS)
    rwa [(fano_indep_iff.2 hT).eRk_eq_encard, encard_coe_eq_coe_finsetCard, hc] at this

theorem fano_eRank : fano.eRank = 3 := by
  have h := fano_eRk Finset.univ
  rw [Finset.coe_univ, ← fano_ground, eRk_ground] at h
  rw [h]
  exact congrArg _ (by decide : fanoRank Finset.univ = 3)

/-- The rank function of the dual of the Fano matroid. -/
def fanoDualRank (S : Finset (Fin 7)) : ℕ := fanoRank Sᶜ + S.card - 3

theorem le_fanoRank_compl (S : Finset (Fin 7)) : 3 ≤ fanoRank Sᶜ + S.card := by
  have h := S.card_compl
  rw [Fintype.card_fin] at h
  have h' := S.card_le_univ
  rw [Fintype.card_fin] at h'
  unfold fanoRank
  split_ifs with h₁ h₂
  · omega
  · obtain ⟨i, hi⟩ := h₂
    rw [hi, card_fanoLine] at h
    omega
  · omega

theorem fano_dual_eRk (S : Finset (Fin 7)) : fano✶.eRk S = fanoDualRank S := by
  have h := fano.eRk_dual_add_eRank (S : Set (Fin 7))
  rw [fano_eRank, fano_ground, ← compl_eq_univ_sdiff, ← Finset.coe_compl, fano_eRk,
    encard_coe_eq_coe_finsetCard] at h
  have h' := le_fanoRank_compl S
  have h₁ : fano✶.eRk S + (3 : ℕ) = (fanoDualRank S : ℕ∞) + (3 : ℕ) := by
    rw [← Nat.cast_add, fanoDualRank, Nat.sub_add_cancel h', Nat.cast_add]
    exact h
  exact (ENat.add_left_injective_of_ne_top (n := (3 : ℕ)) (by simp)) h₁

/-! ### Intervals as lattices of flats -/

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
  [IsAtomistic L]

section Interval

variable {α : Type*} [Finite α] [DecidableEq α] (M : Matroid α) (P : L) (φ : α → L)
  (h : ∀ S : Finset α, (S : Set α) ⊆ M.E → (rk (P ⊔ S.sup φ) : ℕ∞) = rk P + M.eRk S)

include h in
omit [IsAtomistic L] in
theorem le_sup_iff_mem_closure {S : Finset α} (hS : (S : Set α) ⊆ M.E) {e : α} (he : e ∈ M.E) :
    φ e ≤ P ⊔ S.sup φ ↔ e ∈ M.closure S := by
  have h₁ := h S hS
  have h₂ := h (insert e S) (by rw [Finset.coe_insert]; exact insert_subset he hS)
  rw [Finset.sup_insert, sup_left_comm, Finset.coe_insert] at h₂
  have hfin : M.eRk S ≠ ⊤ := eRk_ne_top_iff.2 (M.isRkFinite_set _)
  constructor
  · intro hle
    by_contra hcl
    rw [sup_eq_right.2 hle, h₁, eRk_insert_eq_add_one ⟨he, hcl⟩, ← add_assoc] at h₂
    have h₃ : (rk P : ℕ∞) + M.eRk S ≠ ⊤ := by simp [hfin]
    exact (ENat.lt_add_one_iff h₃).2 le_rfl |>.ne h₂
  · intro hcl
    have h₃ : M.eRk (insert e (S : Set α)) = M.eRk S := by
      refine le_antisymm ?_ (M.eRk_mono (subset_insert _ _))
      rw [← M.eRk_closure_eq (S : Set α)]
      exact M.eRk_mono (insert_subset hcl (M.subset_closure _ hS))
    rw [h₃, ← h₁] at h₂
    have h₄ : P ⊔ S.sup φ = φ e ⊔ (P ⊔ S.sup φ) :=
      eq_of_rk_le le_sup_right (by exact_mod_cast h₂.le)
    exact h₄ ▸ le_sup_left

variable (hP : ∀ K, P ⋖ K → ∃ e ∈ M.E, K = P ⊔ φ e)

/-- **An interval of a geometric lattice as a lattice of flats.** The points of the interval
`[P, ⊤]` are the flats `P ⊔ φ e` for the elements `e` of the matroid `M`, and the ranks agree. -/
noncomputable def intervalOrderIsoFlats : Set.Icc P ⊤ ≃o Flats M := by
  classical
  have hS : ∀ K : L, ∃ S : Finset α, (S : Set α) ⊆ M.E ∧ ∀ e, e ∈ S ↔ e ∈ M.E ∧ φ e ≤ K :=
    fun K => ⟨(Set.toFinite {e | e ∈ M.E ∧ φ e ≤ K}).toFinset, fun e he => by simp_all,
      fun e => by simp⟩
  have hflat : ∀ K : L, P ≤ K → M.IsFlat {e | e ∈ M.E ∧ φ e ≤ K} := by
    intro K hK
    obtain ⟨S, hSE, hSm⟩ := hS K
    have hS' : (S : Set α) = {e | e ∈ M.E ∧ φ e ≤ K} := Set.ext hSm
    rw [← hS', isFlat_iff_closure_eq]
    refine (M.subset_closure _ hSE).antisymm' fun e he => ?_
    have heE := M.closure_subset_ground _ he
    refine (hSm e).2 ⟨heE, ((le_sup_iff_mem_closure M P φ h hSE heE).2 he).trans ?_⟩
    exact sup_le hK (Finset.sup_le fun f hf => ((hSm f).1 hf).2)
  have hinj : ∀ K K' : L, P ≤ K → P ≤ K' → (∀ e ∈ M.E, φ e ≤ K → φ e ≤ K') → K ≤ K' := by
    intro K K' hK hK' hle
    refine le_iff_atom_le_imp.2 fun p hp hpK => ?_
    by_cases hpP : p ≤ P
    · exact hpP.trans hK'
    · obtain ⟨e, he, hPe⟩ := hP _ (covBy_sup_atom hp hpP)
      have h₁ : φ e ≤ K := (le_sup_right.trans hPe.ge).trans (sup_le hK hpK)
      exact (le_sup_right.trans hPe.le).trans (sup_le hK' (hle e he h₁))
  refine (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun K : Set.Icc P ⊤ => (⟨_, hflat K.1 K.2.1⟩ : Flats M)) fun K K' => ?_) fun F => ?_)
  · constructor
    · exact fun hle => hinj _ _ K.2.1 K'.2.1 fun e he h₁ => (hle ⟨he, h₁⟩).2
    · exact fun hle e he => ⟨he.1, he.2.trans hle⟩
  · obtain ⟨S, hS'⟩ := (F : Set α).toFinite.exists_finset_coe
    have hSE : (S : Set α) ⊆ M.E := hS' ▸ F.2.subset_ground
    refine ⟨⟨P ⊔ S.sup φ, le_sup_left, le_top⟩, Subtype.ext (Set.ext fun e => ?_)⟩
    change e ∈ M.E ∧ φ e ≤ P ⊔ S.sup φ ↔ e ∈ (F : Set α)
    constructor
    · rintro ⟨he, hle⟩
      have := (le_sup_iff_mem_closure M P φ h hSE he).1 hle
      rwa [hS', F.2.closure] at this
    · intro he
      refine ⟨F.2.subset_ground he, (le_sup_iff_mem_closure M P φ h hSE
        (F.2.subset_ground he)).2 ?_⟩
      rwa [hS', F.2.closure]

end Interval

/-! ### The Fano plane without one point -/

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_line_of_not_line : ∀ x y z : Fin 7, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    FanoIndep {x, y, z} → ({x, y, z} : Finset (Fin 7)).card = 3 →
    ∃ i, 0 ∉ fanoLine i ∧ ((x ∈ fanoLine i ∧ y ∈ fanoLine i ∧ z ∉ fanoLine i) ∨
      (x ∈ fanoLine i ∧ z ∈ fanoLine i ∧ y ∉ fanoLine i) ∨
      (y ∈ fanoLine i ∧ z ∈ fanoLine i ∧ x ∉ fanoLine i)) := by
  decide

/-- **A criterion for the Fano plane without one point.** The flat `P` has corank three, the flats
that cover `P` are `φ 1, …, φ 6`, and for every line of the Fano plane that does not contain the
point `0` there is a coatom `H i` that contains exactly the flats `φ e` on this line. -/
theorem nonempty_orderIso_fano_delete {P : L} (hr : rk P + 3 = rk (⊤ : L)) (φ H : Fin 7 → L)
    (hφ : ∀ e, e ≠ 0 → P ⋖ φ e) (hinj : ∀ e f, e ≠ 0 → f ≠ 0 → φ e = φ f → e = f)
    (hall : ∀ K, P ⋖ K → ∃ e, e ≠ 0 ∧ K = φ e)
    (hH : ∀ i, 0 ∉ fanoLine i → IsCoatom (H i))
    (hle : ∀ i e, 0 ∉ fanoLine i → e ≠ 0 → (φ e ≤ H i ↔ e ∈ fanoLine i)) :
    Nonempty (Set.Icc P ⊤ ≃o Flats (fano ＼ {0})) := by
  have hE : ∀ {e : Fin 7}, e ∈ (fano ＼ {0}).E ↔ e ≠ 0 := by simp
  have pair : ∀ {e f}, e ≠ 0 → f ≠ 0 → e ≠ f → rk (φ e ⊔ φ f) = rk P + 2 := fun he hf hef =>
    rk_sup_of_covBy (hφ _ he) (hφ _ hf) fun h => hef (hinj _ _ he hf h)
  have triple : ∀ {x y z i}, x ≠ 0 → y ≠ 0 → x ≠ y → z ≠ 0 → 0 ∉ fanoLine i → x ∈ fanoLine i →
      y ∈ fanoLine i → z ∉ fanoLine i → φ x ⊔ φ y ⊔ φ z = ⊤ := by
    intro x y z i hx hy hxy hz hi hxi hyi hzi
    have h₁ : φ x ⊔ φ y = H i := eq_of_rk_le
      (sup_le ((hle i x hi hx).2 hxi) ((hle i y hi hy).2 hyi))
      (by have := pair hx hy hxy; have := isCoatom_iff_rk.1 (hH i hi); omega)
    rw [h₁]
    exact (hH i hi).2 _ (left_lt_sup.2 fun h => hzi ((hle i z hi hz).1 h))
  refine ⟨intervalOrderIsoFlats _ P φ (fun S hS => ?_) fun K hK => ?_⟩
  swap
  · obtain ⟨e, he, rfl⟩ := hall K hK
    exact ⟨e, hE.2 he, (sup_eq_right.2 (hφ e he).le).symm⟩
  have hS' : ∀ e ∈ S, e ≠ 0 := fun e he => hE.1 (hS he)
  have h₀ : (fano ＼ {0}).eRk (S : Set (Fin 7)) = fanoRank S := by
    rw [← fano_eRk]
    exact restrict_eRk_eq _ hS
  rw [h₀, ← Nat.cast_add]
  congr 1
  have mem : ∀ {e}, e ∈ S → φ e ≤ P ⊔ S.sup φ := fun he => (Finset.le_sup he).trans le_sup_right
  unfold fanoRank
  split_ifs with h₁ h₂
  · obtain h₁ | h₁ | h₁ : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    · rw [Finset.card_eq_zero.1 h₁]
      simp
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 h₁
      have := hφ e (hS' e (by simp))
      rw [Finset.sup_singleton, sup_eq_right.2 this.le, rk_of_covBy this, h₁]
    · obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.1 h₁
      have he := hS' e (by simp)
      have hf := hS' f (by simp)
      rw [Finset.sup_insert, Finset.sup_singleton, sup_eq_right.2
        ((hφ e he).le.trans le_sup_left), pair he hf hef, h₁]
  · obtain ⟨i, rfl⟩ := h₂
    have hi : 0 ∉ fanoLine i := fun h => hS' 0 h rfl
    have h₃ : P ⊔ (fanoLine i).sup φ ≤ H i := by
      have : i ∈ fanoLine i := by simp [fanoLine]
      exact sup_le ((hφ i (hS' i this)).le.trans ((hle i i hi (hS' i this)).2 this))
        (Finset.sup_le fun e he => (hle i e hi (hS' e he)).2 he)
    have h₄ := rk_le h₃
    have h₅ := isCoatom_iff_rk.1 (hH i hi)
    have hx : i ∈ fanoLine i := by simp [fanoLine]
    have hy : i + 1 ∈ fanoLine i := by simp [fanoLine]
    have hxy : i ≠ i + 1 := by clear * -; revert i; decide
    have h₆ := rk_le (sup_le (mem hx) (mem hy))
    rw [pair (hS' _ hx) (hS' _ hy) hxy] at h₆
    omega
  · obtain ⟨x, y, z, hxyz, hi, hc⟩ := exists_fanoIndep S (by omega) h₂
    have hx : x ∈ S := hxyz (by simp)
    have hy : y ∈ S := hxyz (by simp)
    have hz : z ∈ S := hxyz (by simp)
    have hne : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at hc <;> have := Finset.card_le_two.trans_eq' hc
        <;> omega
    have htop : P ⊔ S.sup φ = ⊤ := by
      refine top_unique ?_
      obtain ⟨i, hi, h | h | h⟩ := exists_line_of_not_line x y z (hS' x hx) (hS' y hy) (hS' z hz)
        hi hc
      · rw [← triple (hS' x hx) (hS' y hy) hne.1 (hS' z hz) hi h.1 h.2.1 h.2.2]
        exact sup_le (sup_le (mem hx) (mem hy)) (mem hz)
      · rw [← triple (hS' x hx) (hS' z hz) hne.2.1 (hS' y hy) hi h.1 h.2.1 h.2.2]
        exact sup_le (sup_le (mem hx) (mem hz)) (mem hy)
      · rw [← triple (hS' y hy) (hS' z hz) hne.2.2 (hS' x hx) hi h.1 h.2.1 h.2.2]
        exact sup_le (sup_le (mem hy) (mem hz)) (mem hx)
    rw [htop, hr]

end TopComb.TutteHomotopy
