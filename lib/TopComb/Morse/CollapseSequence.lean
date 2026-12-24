module

public import TopComb.Morse.RegularComplex
public import TopComb.Morse.SimplicialRealization

/-!
# The matching given by a sequence of collapses

A sequence of collapses removes free pairs `(a₀, b₀), …, (aₙ₋₁, bₙ₋₁)` from a poset of cells. These
pairs form an acyclic matching.

* `PosetMatching.exists_isAcyclic_of_freePairs`: the statement for a sequence of sets
  `K 0 ⊇ K 1 ⊇ ⋯` in a poset, where `K (i + 1)` is `K i` without the pair `(aᵢ, bᵢ)`.
* `CellPoset.exists_isAcyclic_of_collapsesTo`, `CellPoset.collapsesTo_iff_exists_isAcyclic`: a
  finite CW complex collapses to a subcomplex `L` if and only if there is an acyclic matching on its
  cells with regular pairs whose critical cells are the cells of `L`. For simplicial complexes see
  `PosetMatching.collapsesTo_iff_exists_isAcyclic`.
* `PosetMatching.exists_critical_eq_empty_withBot_iff`: an acyclic matching with one critical
  element, which is minimal, is the same as a complete acyclic matching after adding a smallest
  element. So a finite complex is collapsible if and only if its face poset with the empty cell has
  a complete acyclic matching (`CellPoset.isCollapsible_iff_withBot`,
  `PosetMatching.collapsible_iff_withBot`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Remark 11.14, p. 190.
-/

@[expose] public section

open Relation Set

namespace TopComb

universe u

namespace PosetMatching

variable {P : Type u} [PartialOrder P]

/-- The critical elements are those that do not occur in a pair. -/
theorem mem_critical_iff_forall_pairs {M : PosetMatching P} {x : P} :
    x ∈ M.critical ↔ ∀ p ∈ M.pairs, x ≠ p.1 ∧ x ≠ p.2 := by
  constructor
  · rintro ⟨h₁, h₂⟩ p ⟨hp, hp'⟩
    refine ⟨fun e => h₁ (e ▸ hp), fun e => h₂ ⟨p.1, hp, hp'.trans e.symm⟩⟩
  · refine fun h => ⟨fun hx => (h (x, M.up x) ⟨hx, rfl⟩).1 rfl, ?_⟩
    rintro ⟨a, ha, rfl⟩
    exact (h (a, M.up a) ⟨ha, rfl⟩).2 rfl

/-- **The pairs removed by a sequence of collapses form an acyclic matching.** Let `K 0` be a lower
set of a poset, and for `i < n` let `(a i, b i)` be a free pair of `K i`, that is, `a i < b i` are
elements of `K i` and no other elements of `K i` lie above `a i`. If `K (i + 1)` is obtained from
`K i` by removing this pair, there is an acyclic matching with the pairs `(a i, b i)`, `i < n`. -/
theorem exists_isAcyclic_of_freePairs {n : ℕ} {K : ℕ → Set P} {a b : ℕ → P}
    (h₀ : IsLowerSet (K 0)) (hlt : ∀ i < n, a i < b i) (hmem : ∀ i < n, b i ∈ K i)
    (hfree : ∀ i < n, ∀ x ∈ K i, a i ≤ x → x = a i ∨ x = b i)
    (hK : ∀ i < n, K (i + 1) = K i \ {a i, b i}) :
    ∃ M : PosetMatching P, M.IsAcyclic ∧ M.pairs = {p | ∃ i < n, p = (a i, b i)} ∧
      K 0 \ K n = {x | x ∉ M.critical} := by
  have hlow : ∀ i ≤ n, IsLowerSet (K i) := by
    intro i
    induction i with
    | zero => exact fun _ => h₀
    | succ i ih =>
      intro hi
      rw [hK i hi]
      rintro y x hxy ⟨hy, hy'⟩
      refine ⟨ih (by omega) hxy hy, ?_⟩
      rintro (rfl | rfl)
      · exact hy' (hfree i hi y hy hxy)
      · exact hy' (hfree i hi y hy ((hlt i hi).le.trans hxy))
  have hanti : ∀ i j, i ≤ j → j ≤ n → K j ⊆ K i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => subset_rfl
    | succ j _ ih =>
      intro hj
      rw [hK j hj]
      exact sdiff_subset.trans (ih (by omega))
  have hamem : ∀ i < n, a i ∈ K i := fun i hi => hlow i hi.le (hlt i hi).le (hmem i hi)
  -- Elements of a later pair are different from those of an earlier one.
  have hne : ∀ i j, i < j → j < n → ∀ x ∈ K j, x ≠ a i ∧ x ≠ b i := by
    intro i j hij hj x hx
    have h := hanti (i + 1) j hij hj.le hx
    rw [hK i (by omega)] at h
    exact ⟨fun e => h.2 (Or.inl e), fun e => h.2 (Or.inr e)⟩
  let S : Set (P × P) := {p | ∃ i < n, p = (a i, b i)}
  have hcov : ∀ p ∈ S, p.1 ⋖ p.2 := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨hlt i hi, fun c hac hcb => ?_⟩
    rcases hfree i hi c (hlow i hi.le hcb.le (hmem i hi)) hac.le with rfl | rfl
    exacts [hac.false, hcb.false]
  have hin : ∀ i < n, ∀ x, x = a i ∨ x = b i → x ∈ K i := by
    rintro i hi x (rfl | rfl)
    exacts [hamem i hi, hmem i hi]
  have huniq : ∀ p ∈ S, ∀ q ∈ S, ∀ x, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ x hx hx'
    rcases lt_trichotomy i j with h | rfl | h
    · have := hne i j h hj x (hin j hj x hx')
      exact (hx.elim this.1 this.2).elim
    · rfl
    · have := hne j i h hi x (hin i hi x hx)
      exact (hx'.elim this.1 this.2).elim
  have hpairs := pairs_ofPairs S hcov huniq
  refine ⟨ofPairs S hcov huniq, ?_, hpairs, ?_⟩
  · -- The position in the sequence decreases along steps.
    have hpos : ∀ x ∈ (ofPairs S hcov huniq).lower,
        ∃ i < n, x = a i ∧ (ofPairs S hcov huniq).up x = b i := fun x hx => by
      obtain ⟨i, hi, h⟩ := hpairs ▸ (mk_mem_pairs.mpr ⟨hx, rfl⟩ :
        (x, (ofPairs S hcov huniq).up x) ∈ (ofPairs S hcov huniq).pairs)
      exact ⟨i, hi, congrArg Prod.fst h, congrArg Prod.snd h⟩
    choose! f hf hfa hfb using hpos
    refine isAcyclic_of_strictMono_step (fun x => OrderDual.toDual (f x)) fun x y h => ?_
    obtain ⟨hx, hy, hxy, hlt'⟩ := h
    refine OrderDual.toDual_lt_toDual.mpr (lt_of_not_ge fun hle => ?_)
    rcases hle.lt_or_eq with hle | e
    · rw [hfa x hx, hfb y hy] at hlt'
      have hb := hmem _ (hf y hy)
      have := hne _ _ hle (hf y hy) _ hb
      exact (hfree _ (hf x hx) _ (hanti _ _ hle.le (hf y hy).le hb) hlt'.le).elim this.1 this.2
    · exact hxy (by rw [hfa x hx, hfa y hy, e])
  · ext x
    change x ∈ K 0 \ K n ↔ ¬ x ∈ (ofPairs S hcov huniq).critical
    rw [mem_critical_iff_forall_pairs, hpairs]
    push Not
    constructor
    · rintro ⟨hx₀, hxn⟩
      by_contra! h
      have key : ∀ i ≤ n, x ∈ K i := by
        intro i
        induction i with
        | zero => exact fun _ => hx₀
        | succ i ih =>
          intro hi
          rw [hK i hi]
          have h := h _ ⟨i, hi, rfl⟩
          exact ⟨ih (by omega), fun e => e.elim h.1 h.2⟩
      exact hxn (key n le_rfl)
    · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
      have h : x = a i ∨ x = b i := or_iff_not_imp_left.mpr h
      refine ⟨hanti 0 i (Nat.zero_le _) hi.le (hin i hi x h), fun hxn => ?_⟩
      have := hanti (i + 1) n hi le_rfl hxn
      rw [hK i hi] at this
      exact this.2 h

/-! ### Complete matchings after adding a smallest element -/

/-- **One critical vertex or the empty cell.** For a poset `P` there is an acyclic matching with
exactly one critical element, which is minimal in `P`, if and only if there is an acyclic matching
without critical elements on `P` with a smallest element added. -/
theorem exists_critical_eq_empty_withBot_iff :
    (∃ N : PosetMatching (WithBot P), N.IsAcyclic ∧ N.critical = ∅) ↔
      ∃ M : PosetMatching P, M.IsAcyclic ∧ ∃ v, IsMin v ∧ M.critical = {v} := by
  classical
  constructor
  · rintro ⟨N, hN, hcrit⟩
    have hbot : (⊥ : WithBot P) ∈ N.lower := by
      rcases N.mem_lower_or_upper_or_critical ⊥ with h | ⟨a, ha, h⟩ | h
      · exact h
      · exact (not_lt_bot (h ▸ lt_up ha)).elim
      · exact (hcrit ▸ h : (⊥ : WithBot P) ∈ (∅ : Set (WithBot P))).elim
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp (lt_up hbot).ne'
    let f : P ↪o WithBot P := WithBot.coeOrderHom
    have hf : ∀ x : P, f x = (x : WithBot P) := fun _ => rfl
    refine ⟨N.comap f, hN.comap f, v, fun w hw => ?_, ?_⟩
    · rcases hw.lt_or_eq with h | h
      · exact ((N.covBy_up hbot).2 (WithBot.bot_lt_coe w) (hv ▸ WithBot.coe_lt_coe.mpr h)).elim
      · exact h.ge
    · ext x
      rw [mem_singleton_iff, mem_critical_iff_forall_pairs]
      constructor
      · intro h
        by_contra hxv
        rcases N.mem_lower_or_upper_or_critical (x : WithBot P) with hx | ⟨y, hy, hx⟩ | hx
        · obtain ⟨z, hz⟩ := WithBot.ne_bot_iff_exists.mp
            (bot_lt_iff_ne_bot.mp ((WithBot.bot_lt_coe x).trans (lt_up hx)))
          exact (h (x, z) (mk_mem_pairs_comap.mpr ⟨hx, hz.symm⟩)).1 rfl
        · rcases eq_or_ne y ⊥ with rfl | hy'
          · exact hxv (WithBot.coe_injective (hx.symm.trans hv.symm))
          · obtain ⟨z, rfl⟩ := WithBot.ne_bot_iff_exists.mp hy'
            exact (h (z, x) (mk_mem_pairs_comap.mpr ⟨hy, hx⟩)).2 rfl
        · exact (hcrit ▸ hx : (x : WithBot P) ∈ (∅ : Set (WithBot P))).elim
      · rintro rfl ⟨y, z⟩ hp
        have hp := mk_mem_pairs_comap.mp hp
        have hb : (⊥, (x : WithBot P)) ∈ N.pairs := ⟨hbot, hv.symm⟩
        constructor
        · rintro rfl
          have := pairs_unique hp hb (Or.inl rfl) (Or.inr rfl)
          exact WithBot.coe_ne_bot (congrArg Prod.fst this)
        · rintro rfl
          have := pairs_unique hp hb (Or.inr rfl) (Or.inr rfl)
          exact WithBot.coe_ne_bot (congrArg Prod.fst this)
  · rintro ⟨M, hM, v, hv, hcrit⟩
    let S : Set (WithBot P × WithBot P) :=
      insert (⊥, (v : WithBot P)) {p | ∃ q ∈ M.pairs, p = ((q.1 : WithBot P), (q.2 : WithBot P))}
    have hvc : v ∈ M.critical := hcrit ▸ mem_singleton v
    have hvp := mem_critical_iff_forall_pairs.mp hvc
    have hcov : ∀ p ∈ S, p.1 ⋖ p.2 := by
      rintro _ (rfl | ⟨q, ⟨hq, hq'⟩, rfl⟩)
      · exact WithBot.bot_covBy_coe.mpr hv
      · exact WithBot.coe_covBy_coe.mpr (hq' ▸ M.covBy_up hq)
    have hbv : ∀ q ∈ M.pairs, ∀ x : WithBot P, x = ⊥ ∨ x = v →
        ¬ (x = (q.1 : WithBot P) ∨ x = (q.2 : WithBot P)) := by
      rintro q hq x (rfl | rfl) (h | h)
      · exact WithBot.bot_ne_coe h
      · exact WithBot.bot_ne_coe h
      · exact (hvp q hq).1 (WithBot.coe_injective h)
      · exact (hvp q hq).2 (WithBot.coe_injective h)
    have huniq : ∀ p ∈ S, ∀ q ∈ S, ∀ x, (x = p.1 ∨ x = p.2) → (x = q.1 ∨ x = q.2) → p = q := by
      rintro _ (rfl | ⟨p, hp, rfl⟩) _ (rfl | ⟨q, hq, rfl⟩) x hx hx'
      · rfl
      · exact (hbv q hq x hx hx').elim
      · exact (hbv p hp x hx' hx).elim
      · have key : p = q := by
          obtain ⟨y, rfl⟩ : ∃ y : P, x = y := hx.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
          simp only [WithBot.coe_inj] at hx hx'
          exact pairs_unique hp hq hx hx'
        rw [key]
    have hpairs := pairs_ofPairs S hcov huniq
    set N := ofPairs S hcov huniq
    have hlow : ∀ x : P, (x : WithBot P) ∈ N.lower → x ∈ M.lower ∧ N.up x = M.up x := by
      intro x hx
      rcases (hpairs ▸ (mk_mem_pairs.mpr ⟨hx, rfl⟩ : ((x : WithBot P), N.up x) ∈ N.pairs) :
        ((x : WithBot P), N.up x) ∈ S) with h | ⟨⟨y, z⟩, hq, h⟩
      · exact (WithBot.coe_ne_bot (congrArg Prod.fst h)).elim
      · obtain rfl : x = y := WithBot.coe_injective (congrArg Prod.fst h)
        exact ⟨hq.1, (congrArg Prod.snd h).trans (congrArg _ hq.2.symm)⟩
    have hbl : (⊥ : WithBot P) ∈ N.lower ∧ N.up ⊥ = v := by
      have : ((⊥ : WithBot P), (v : WithBot P)) ∈ N.pairs := hpairs ▸ mem_insert _ _
      exact this
    refine ⟨N, ?_, ?_⟩
    · -- No step ends in `⊥`, since `⊥` is the only element below `v`.
      have hstep : ∀ x y, N.Step x y → y ≠ ⊥ := by
        rintro x _ ⟨hx, -, hxy, hlt⟩ rfl
        rw [hbl.2] at hlt
        obtain ⟨z, rfl⟩ := WithBot.ne_bot_iff_exists.mp hxy
        have hlt := WithBot.coe_lt_coe.mp hlt
        exact hlt.not_ge (hv hlt.le)
      have key : ∀ x y, TransGen N.Step x y → ∀ x' y' : P, x = x' → y = y' →
          TransGen M.Step x' y' := by
        intro x y h
        have base : ∀ x' y' : P, N.Step x' y' → M.Step x' y' := fun x' y' h =>
          ⟨(hlow x' h.1).1, (hlow y' h.2.1).1, fun e => h.2.2.1 (congrArg _ e), by
            have := h.2.2.2
            rw [(hlow y' h.2.1).2] at this
            exact WithBot.coe_lt_coe.mp this⟩
        induction h with
        | single h =>
          rintro x' y' rfl rfl
          exact .single (base _ _ h)
        | @tail z y h₁ h₂ ih =>
          rintro x' y' rfl rfl
          have hz : z ≠ ⊥ := by
            cases h₁ with
            | single h => exact hstep _ _ h
            | tail _ h => exact hstep _ _ h
          obtain ⟨z', rfl⟩ := WithBot.ne_bot_iff_exists.mp hz
          exact (ih x' z' rfl rfl).tail (base _ _ h₂)
      intro x hx
      have hx' : x ≠ ⊥ := by
        cases hx with
        | single h => exact hstep _ _ h
        | tail _ h => exact hstep _ _ h
      obtain ⟨y, rfl⟩ := WithBot.ne_bot_iff_exists.mp hx'
      exact hM y (key _ _ hx y y rfl rfl)
    · refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      rw [mem_critical_iff_forall_pairs, hpairs] at hx
      induction x using WithBot.recBotCoe with
      | bot => exact (hx _ (mem_insert _ _)).1 rfl
      | coe x =>
        by_cases hxv : x = v
        · exact (hx _ (mem_insert _ _)).2 (congrArg _ hxv)
        · have : x ∉ M.critical := by rwa [hcrit]
          rw [mem_critical_iff_forall_pairs] at this
          push Not at this
          obtain ⟨p, hp, h⟩ := this
          have hx := hx _ (Or.inr ⟨p, hp, rfl⟩)
          exact hx.2 (congrArg _ (h fun e => hx.1 (congrArg _ e)))

/-! ### Simplicial complexes -/

section Simplicial

open TauCeti.SetLike PreAbstractSimplicialComplex

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι}

/-- A minimal face is a vertex. -/
theorem isMin_face_iff {σ : Face K} : IsMin σ ↔ σ.1.card = 1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces σ.2).1
    have hsub : ({x} : Finset ι) ⊆ σ.1 := Finset.singleton_subset_iff.mpr hx
    have hK : ({x} : Finset ι) ∈ K :=
      (K.isRelLowerSet_faces σ.2).2 hsub (Finset.singleton_nonempty x)
    have := Finset.Subset.antisymm hsub (h (b := ⟨{x}, hK⟩) hsub)
    rw [← this, Finset.card_singleton]
  · intro h τ hτ
    refine (Finset.eq_of_subset_of_card_le hτ ?_).ge
    rw [h]
    exact (K.isRelLowerSet_faces τ.2).1.card_pos

/-- A finite simplicial complex is collapsible if and only if there is an acyclic matching on its
nonempty faces with exactly one critical face, which is a vertex. -/
theorem collapsible_iff_exists_isAcyclic (hK : K.faces.Finite) : Collapsible K ↔
    ∃ M : PosetMatching (Face K), M.IsAcyclic ∧ ∃ v, IsMin v ∧ M.critical = {v} := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := collapsible_iff.mp h
    obtain ⟨M, hM, hcrit⟩ := exists_isAcyclic_of_collapsesTo hv
    refine ⟨M, hM, ⟨{v}, point_le_iff.mp hv.le⟩, isMin_face_iff.mpr (Finset.card_singleton v), ?_⟩
    ext σ
    rw [hcrit, mem_point, mem_singleton_iff, Subtype.ext_iff]
  · rintro ⟨M, hM, ⟨σ, hσ⟩, hmin, hcrit⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (isMin_face_iff.mp hmin)
    exact collapsible_of_critical_eq hM hK hσ hcrit

/-- **Collapsible complexes and complete matchings.** A finite simplicial complex is collapsible if
and only if its face poset, with the empty face as smallest element, has an acyclic matching without
critical elements. -/
theorem collapsible_iff_withBot (hK : K.faces.Finite) : Collapsible K ↔
    ∃ N : PosetMatching (WithBot (Face K)), N.IsAcyclic ∧ N.critical = ∅ :=
  (collapsible_iff_exists_isAcyclic hK).trans exists_critical_eq_empty_withBot_iff.symm

/-- An acyclic matching on the nonempty faces of a finite nonempty simplicial complex has a critical
face. -/
theorem IsAcyclic.critical_nonempty (hK : K.faces.Finite) [Nonempty (Face K)]
    {M : PosetMatching (Face K)} (hM : M.IsAcyclic) : M.critical.Nonempty := by
  classical
  by_contra hne
  have hcrit := not_nonempty_iff_eq_empty.mp hne
  have h : CollapsesTo K ⊥ := collapsesTo_of_critical_eq hM hK bot_le fun σ => by
    rw [hcrit]
    exact iff_of_false (notMem_empty _) (fun h => h.elim)
  obtain ⟨σ⟩ := ‹Nonempty (Face K)›
  -- The last complex in the sequence that is not empty has a free pair, whose vertices remain.
  refine h.property_of_elementaryCollapsesTo (p := fun L => L ≠ ⊥) (fun A B hAB _ => ?_)
    (fun e => (e ▸ σ.2 : σ.1 ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim) rfl
  obtain ⟨a, b, hfree, hcov, hmem⟩ := hAB.exists_pair
  intro hB
  have hcard := (Finset.covBy_iff_card_sdiff_eq_one.mp hcov).2
  have hane := (A.isRelLowerSet_faces hfree.lower_mem).1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hyb : y ∈ b \ a := hy ▸ Finset.mem_singleton_self y
  rw [Finset.mem_sdiff] at hyb
  have hyA : ({y} : Finset ι) ∈ A := (A.isRelLowerSet_faces hfree.upper_mem).2
    (Finset.singleton_subset_iff.mpr hyb.1) (Finset.singleton_nonempty y)
  have : ({y} : Finset ι) ∈ B := (hmem _).mpr ⟨hyA, fun e => hyb.2 (e ▸
    Finset.mem_singleton_self y), fun e => by
      obtain ⟨z, hz⟩ := hane
      have hz' : z ∈ ({y} : Finset ι) := e ▸ hcov.lt.le hz
      exact hyb.2 (Finset.mem_singleton.mp hz' ▸ hz)⟩
  exact (hB ▸ this : ({y} : Finset ι) ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim

end Simplicial

end PosetMatching

/-! ### CW complexes -/

namespace CellPoset

open Topology Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

omit [T2Space X] in
/-- A sequence of steps of a relation, indexed by an initial segment of `ℕ`. -/
theorem exists_sequence_of_reflTransGen {α : Type*} {r : α → α → Prop} {x y : α}
    (h : ReflTransGen r x y) :
    ∃ (n : ℕ) (s : ℕ → α), s 0 = x ∧ s n = y ∧ ∀ i < n, r (s i) (s (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | @tail y z _ hyz ih =>
    obtain ⟨n, s, h₀, hn, hs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then s i else z, by simpa using h₀, by simp, fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h | rfl
    · simpa [h.le, Nat.succ_le_iff.mpr h] using hs i h
    · simpa [hn] using hyz

/-- **The matching given by a sequence of collapses, for CW complexes.** If the CW complex `C`
collapses to the subcomplex `L`, there is an acyclic matching on the cells of `C` whose pairs are
regular and whose critical cells are the cells of `L`. Its pairs are the pairs of cells that are
removed in the given sequence (`PosetMatching.exists_isAcyclic_of_freePairs`). -/
theorem exists_isAcyclic_of_collapsesTo {L : Subcomplex C} (h : CollapsesTo ⊤ L) :
    ∃ M : PosetMatching (CellPoset C), M.IsAcyclic ∧
      (∀ a ∈ M.lower, IsRegularPair a (M.up a)) ∧ M.critical = cells L := by
  obtain ⟨n, E, h₀, hn, hE⟩ := exists_sequence_of_reflTransGen h
  rcases isEmpty_or_nonempty (CellPoset C) with hC | hC
  · exact ⟨default, fun x => isEmptyElim x, fun x => isEmptyElim x, Subsingleton.elim _ _⟩
  choose! a b hfree hcells using hE
  obtain ⟨M, hM, hpairs, hcrit⟩ := PosetMatching.exists_isAcyclic_of_freePairs (n := n)
    (K := fun i => cells (E i)) (isLowerSet_cells (E 0)) (fun i hi => (hfree i hi).lt)
    (fun i hi => (hfree i hi).upper_mem) (fun i hi => (hfree i hi).eq_or_eq) hcells
  refine ⟨M, hM, fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi, h⟩ := (hpairs ▸ (PosetMatching.mk_mem_pairs.mpr ⟨hx, rfl⟩ :
      (x, M.up x) ∈ M.pairs) : (x, M.up x) ∈ {p | ∃ i < n, p = (a i, b i)})
    rw [show M.up x = b i from congrArg Prod.snd h, show x = a i from congrArg Prod.fst h]
    exact (hfree i hi).toIsRegularPair
  · ext x
    have h := Set.ext_iff.mp hcrit x
    rw [h₀, hn, mem_sdiff, mem_ofPred_eq] at h
    have h' : (x ∉ cells L) ↔ x ∉ M.critical := (and_iff_right trivial).symm.trans h
    exact (not_iff_not.mp h').symm

/-- **Collapses and acyclic matchings.** A finite CW complex collapses to a subcomplex `L` if and
only if there is an acyclic matching on its cells with regular pairs whose critical cells are the
cells of `L`. -/
theorem collapsesTo_iff_exists_isAcyclic [RelCWComplex.Finite C] {L : Subcomplex C} :
    CollapsesTo ⊤ L ↔ ∃ M : PosetMatching (CellPoset C), M.IsAcyclic ∧
      (∀ a ∈ M.lower, IsRegularPair a (M.up a)) ∧ M.critical = cells L :=
  ⟨exists_isAcyclic_of_collapsesTo, fun ⟨_, hM, hreg, h⟩ => hM.collapsesTo hreg h.symm⟩

section Regular

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {K : Set Y} [CWComplex K]

omit [T2Space Y] in
/-- A cell is minimal if and only if it is a vertex. -/
theorem isMin_iff_dim_eq_zero {x : CellPoset K} : IsMin x ↔ x.dim = 0 := by
  constructor
  · intro h
    by_contra hx
    have : Nonempty (Fin x.dim) := ⟨⟨0, Nat.pos_of_ne_zero hx⟩⟩
    obtain ⟨y, hy⟩ : (Metric.sphere (0 : Fin x.dim → ℝ) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hp : map x.dim x.cell y ∈ x.frontier := mem_image_of_mem _ hy
    obtain h' | ⟨z, hz⟩ := mem_iff.mp (cellFrontier_subset_complex _ _ hp)
    · exact h'.elim
    · exact h.not_lt (lt_of_frontier ⟨_, hz, hp⟩)
  · intro h
    exact fun y hy => (hy.eq_or_lt.resolve_right fun hlt => by
      have := dim_strictMono hlt
      omega).ge

/-- A CW complex is collapsible if it collapses to a vertex, by the successive removal of free pairs
of cells. -/
def IsCollapsible (K : Set Y) [CWComplex K] : Prop :=
  ∃ (v : CellPoset K) (L : Subcomplex K), v.dim = 0 ∧ cells L = {v} ∧ CollapsesTo ⊤ L

/-- A finite regular CW complex is collapsible if and only if there is an acyclic matching on its
cells with exactly one critical cell, which is a vertex. -/
theorem isCollapsible_iff_exists_isAcyclic [CW.IsRegularCW K] [RelCWComplex.Finite K] :
    IsCollapsible K ↔ ∃ M : PosetMatching (CellPoset K), M.IsAcyclic ∧
      ∃ v, IsMin v ∧ M.critical = {v} := by
  constructor
  · rintro ⟨v, L, hv, hL, h⟩
    obtain ⟨M, hM, -, hcrit⟩ := exists_isAcyclic_of_collapsesTo h
    exact ⟨M, hM, v, isMin_iff_dim_eq_zero.mpr hv, hcrit.trans hL⟩
  · rintro ⟨M, hM, v, hv, hcrit⟩
    have hlow : IsLowerSet ({v} : Set (CellPoset K)) := by
      rintro _ x hx rfl
      exact le_antisymm hx (hv hx)
    refine ⟨v, subcomplex _ hlow, isMin_iff_dim_eq_zero.mp hv, cells_subcomplex _ _, ?_⟩
    exact hM.collapsesTo (fun a ha => isRegularPair_of_isRegularCW (PosetMatching.covBy_up _ ha))
      ((cells_subcomplex _ _).trans hcrit.symm)

/-- **Collapsible complexes and complete matchings.** A finite regular CW complex is collapsible if
and only if its poset of cells, with the empty cell as smallest element, has an acyclic matching
without critical elements. -/
theorem isCollapsible_iff_withBot [CW.IsRegularCW K] [RelCWComplex.Finite K] :
    IsCollapsible K ↔
      ∃ N : PosetMatching (WithBot (CellPoset K)), N.IsAcyclic ∧ N.critical = ∅ :=
  isCollapsible_iff_exists_isAcyclic.trans
    PosetMatching.exists_critical_eq_empty_withBot_iff.symm

end Regular

end CellPoset

end TopComb
