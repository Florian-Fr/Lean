module

public import Mathlib.Order.KrullDimension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TopComb.CohenMacaulay.Purity

/-!
# Pure posets and face posets

A partially ordered set `P` is pure of rank `r` if all its maximal chains have `r + 1` elements
(`IsPureOfRank`).

* `IsPureOfRank.krullDim_eq`: the supremum of the lengths of the chains of `P` is `r`.
* `IsPureOfRank.bijOn_height`: the rank function `x ↦ rank P_{≤ x}`, in Mathlib `Order.height`,
  maps every maximal chain bijectively onto `{0, …, r}`.
* `height_face`, `krullDim_face_le_iff`: the rank of a face in the poset of faces of a
  simplicial complex is its dimension, and the rank of the face poset is the dimension of the
  complex.
* `isPureOfRank_face_iff`: the face poset is pure of rank `d` if and only if the complex is nonempty
  and pure of dimension `d`.
* `exists_isGLB_faceLattice`, `exists_isLUB_faceLattice`: the poset of faces with an additional
  smallest and an additional greatest element is a lattice.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, (9.2) and (9.3).
-/

@[expose] public section

open Order Set

namespace TopComb.SimplicialTopology

/-! ### Pure posets -/

section Pure

/-- A partially ordered set is pure of rank `r` if every maximal chain is finite with `r + 1`
elements. -/
def IsPureOfRank (P : Type*) [PartialOrder P] (r : ℕ) : Prop :=
  ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = r + 1

variable {P : Type*} [PartialOrder P] {r : ℕ}

namespace IsPureOfRank

variable (h : IsPureOfRank P r)
include h

theorem finite {C : Set P} (hC : IsMaxChain (· ≤ ·) C) : C.Finite :=
  finite_of_ncard_ne_zero (by rw [h C hC]; omega)

theorem length_le (p : LTSeries P) : p.length ≤ r := by
  have hc : IsChain (· ≤ ·) (range p) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact (le_total i j).imp (fun hij => p.monotone hij) fun hij => p.monotone hij
  obtain ⟨C, hCm, hpC⟩ := hc.exists_maxChain
  have h1 := ncard_le_ncard hpC (h.finite hCm)
  rw [h _ hCm, ncard_range_of_injective p.strictMono.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h1
  omega

theorem height_le (x : P) : height x ≤ r :=
  Order.height_le fun p _ => by exact_mod_cast h.length_le p

/-- **The rank function of a pure poset.** The function `x ↦ rank P_{≤ x}` maps every maximal
chain bijectively onto `{0, …, r}`. -/
theorem bijOn_height {C : Set P} (hC : IsMaxChain (· ≤ ·) C) :
    BijOn (height : P → ℕ∞) C ((↑) '' {i : ℕ | i ≤ r}) := by
  have hfin (x : P) : height x < ⊤ := (h.height_le x).trans_lt (ENat.natCast_lt_top r)
  have hinj : InjOn (height : P → ℕ∞) C := by
    intro x hx y hy hxy
    by_contra hne
    rcases (hC.isChain hx hy hne) with hle | hle
    · exact (height_strictMono (lt_of_le_of_ne hle hne) (hfin x)).ne hxy
    · exact (height_strictMono (lt_of_le_of_ne hle (Ne.symm hne)) (hfin y)).ne hxy.symm
  have hmaps : MapsTo (height : P → ℕ∞) C ((↑) '' {i : ℕ | i ≤ r}) := fun x _ => by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hfin x).ne
    refine ⟨n, ?_, hn⟩
    have := h.height_le x
    rw [← hn] at this
    exact_mod_cast this
  have hF : {i : ℕ | i ≤ r}.Finite := finite_Iic r
  refine ⟨hmaps, hinj, ?_⟩
  refine (eq_of_subset_of_ncard_le (mapsTo_iff_image_subset.1 hmaps) ?_ (hF.image _)).symm.subset
  rw [hinj.ncard_image, h C hC, ncard_image_of_injective _ Nat.cast_injective]
  exact (Set.ncard_eq_toFinset_card' (Iic r)).trans_le (by simp)

theorem nonempty : Nonempty P := by
  by_contra hP
  rw [not_nonempty_iff] at hP
  have h1 := h _ maxChain_spec
  rw [eq_empty_of_isEmpty (maxChain _), ncard_empty] at h1
  omega

/-- The supremum of the lengths of the chains of a pure poset of rank `r` is `r`. -/
theorem krullDim_eq : krullDim P = r := by
  have := h.nonempty
  refine le_antisymm (iSup_le fun p => by exact_mod_cast h.length_le p) ?_
  obtain ⟨x, -, hx⟩ := (h.bijOn_height maxChain_spec).surjOn
    ⟨r, le_refl r, rfl⟩
  have h1 := height_le_krullDim x
  rw [hx] at h1
  exact_mod_cast h1

end IsPureOfRank

end Pure

/-! ### Face posets -/

section Faces

open TauCeti.SetLike PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex

variable {V : Type*} {K : PreAbstractSimplicialComplex V}

theorem card_pos_of_mem {σ : Finset V} (h : σ ∈ K) : 0 < σ.card :=
  Finset.card_pos.2 (K.isRelLowerSet_faces h).1

/-- The rank of a face in the face poset is its dimension. -/
theorem height_face (σ : Face K) : height σ = ((σ.1.card - 1 : ℕ) : ℕ∞) := by
  classical
  induction hn : σ.1.card using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    subst hn
    have hpos := card_pos_of_mem σ.2
    refine le_antisymm (height_le_coe_iff.2 fun τ hτ => ?_) ?_
    · have hlt : τ.1.card < σ.1.card := Finset.card_lt_card hτ
      have hτ0 := card_pos_of_mem τ.2
      rw [ih _ hlt τ rfl]
      exact_mod_cast (by omega : τ.1.card - 1 < σ.1.card - 1)
    · rcases Nat.lt_or_ge 1 σ.1.card with h1 | h1
      · obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
        have hc := Finset.card_erase_of_mem hv
        have hne : (σ.1.erase v).Nonempty := Finset.card_pos.1 (by omega)
        let τ : Face K := ⟨σ.1.erase v, (K.isRelLowerSet_faces σ.2).2 (Finset.erase_subset _ _) hne⟩
        have hτ : τ < σ := Finset.erase_ssubset hv
        have h2 := height_add_one_le hτ
        rw [ih _ (by change (σ.1.erase v).card < _; omega) τ rfl] at h2
        refine le_trans ?_ h2
        exact_mod_cast (by change _ ≤ (σ.1.erase v).card - 1 + 1; omega)
      · rw [show σ.1.card - 1 = 0 by omega]
        exact zero_le

/-- The rank of the face poset is at most `d` if and only if the dimension of the complex is at most
`d`. -/
theorem krullDim_face_le_iff {d : ℕ} : krullDim (Face K) ≤ d ↔ ∀ σ ∈ K, σ.card ≤ d + 1 := by
  constructor
  · intro h σ hσ
    have h1 := (height_le_krullDim (⟨σ, hσ⟩ : Face K)).trans h
    rw [height_face] at h1
    have h2 : σ.card - 1 ≤ d := by exact_mod_cast h1
    omega
  · intro h
    refine iSup_le fun p => ?_
    have h1 := (length_le_height_last (p := p)).trans (height_face _).le
    have h2 := h _ p.last.2
    have h3 : p.length ≤ p.last.1.card - 1 := by exact_mod_cast h1
    exact_mod_cast (by omega : p.length ≤ d)

/-- A finite maximal chain of faces of a nonempty complex has a greatest element, which is a maximal
face, and its number of elements is the number of vertices of this face. -/
theorem exists_card_eq_of_isMaxChain [Nonempty (Face K)] {C : Set (Face K)}
    (hC : IsMaxChain (· ≤ ·) C) (hfin : C.Finite) :
    ∃ τ ∈ C, Maximal (· ∈ K) τ.1 ∧ C.ncard = τ.1.card := by
  classical
  have hne : C.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    obtain ⟨σ⟩ := ‹Nonempty (Face K)›
    have := hC.2 (IsChain.singleton (a := σ)) (by rw [h0]; exact empty_subset _)
    rw [h0] at this
    exact (singleton_nonempty σ).ne_empty this.symm
  have hcmp {σ τ : Face K} (hσ : σ ∈ C) (hτ : τ ∈ C) : σ ≤ τ ∨ τ ≤ σ := hC.isChain.total hσ hτ
  have hmem {σ : Face K} (h : ∀ τ ∈ C, σ ≤ τ ∨ τ ≤ σ) : σ ∈ C := by
    have h1 : IsChain (· ≤ ·) (insert σ C) := hC.isChain.insert fun τ hτ _ => h τ hτ
    rw [hC.2 h1 (subset_insert _ _)]
    exact mem_insert _ _
  have hsub {σ τ : Face K} (hσ : σ ∈ C) (hτ : τ ∈ C) (h : σ.1.card ≤ τ.1.card) : σ ≤ τ := by
    rcases hcmp hσ hτ with h1 | h1
    · exact h1
    · exact (Subtype.ext (Finset.eq_of_subset_of_card_le h1 h)).ge
  obtain ⟨τ, hτC, hτ⟩ := exists_max_image C (fun σ => σ.1.card) hfin hne
  have hmax : Maximal (· ∈ K) τ.1 := ⟨τ.2, fun ρ hρ hle => by
    have h1 : (⟨ρ, hρ⟩ : Face K) ∈ C := hmem fun σ hσ =>
      Or.inr ((hsub hσ hτC (hτ σ hσ)).trans hle)
    exact hsub h1 hτC (hτ _ h1)⟩
  refine ⟨τ, hτC, hmax, ?_⟩
  have hbij : BijOn (fun σ : Face K => σ.1.card) C (Icc 1 τ.1.card) := by
    refine ⟨fun σ hσ => ⟨card_pos_of_mem σ.2, hτ σ hσ⟩, fun σ hσ ρ hρ h =>
      le_antisymm (hsub hσ hρ (le_of_eq h)) (hsub hρ hσ (le_of_eq h.symm)), fun n hn => ?_⟩
    obtain ⟨hn1, hn2⟩ := hn
    obtain ⟨σ, ⟨hσC, hσn⟩, hσ⟩ := exists_min_image {σ ∈ C | n ≤ σ.1.card} (fun σ => σ.1.card)
      (hfin.subset (sep_subset _ _)) ⟨τ, hτC, hn2⟩
    obtain ⟨A, hAσ, hAn, hA⟩ : ∃ A : Finset V, A ⊆ σ.1 ∧ A.card ≤ n ∧
        ∀ ρ ∈ C, ρ.1.card < n → ρ.1 ⊆ A := by
      by_cases h0 : {ρ ∈ C | ρ.1.card < n}.Nonempty
      · obtain ⟨ρ, ⟨hρC, hρn⟩, hρ⟩ := exists_max_image _ (fun σ : Face K => σ.1.card)
          (hfin.subset (sep_subset _ _)) h0
        exact ⟨ρ.1, hsub hρC hσC (by omega), hρn.le,
          fun π hπC hπn => hsub hπC hρC (hρ π ⟨hπC, hπn⟩)⟩
      · exact ⟨∅, Finset.empty_subset _, by simp, fun ρ hρC hρn => (h0 ⟨ρ, hρC, hρn⟩).elim⟩
    obtain ⟨B, hAB, hBσ, hB⟩ := Finset.exists_subsuperset_card_eq hAσ hAn hσn
    have hBK : B ∈ K := (K.isRelLowerSet_faces σ.2).2 hBσ (Finset.card_pos.1 (by omega))
    refine ⟨⟨B, hBK⟩, hmem fun ρ hρ => ?_, hB⟩
    rcases Nat.lt_or_ge ρ.1.card n with h | h
    · exact Or.inr ((hA ρ hρ h).trans hAB)
    · exact Or.inl (hBσ.trans (hsub hσC hρ (hσ ρ ⟨hρ, h⟩)))
  rw [← hbij.injOn.ncard_image, hbij.image_eq, Set.ncard_eq_toFinset_card']
  simp

/-- **Pure complexes and pure face posets.** The face poset of a complex is pure of rank `d` if and
only if the complex is nonempty and pure of dimension `d`. -/
theorem isPureOfRank_face_iff {d : ℕ} :
    IsPureOfRank (Face K) d ↔ (∃ σ, σ ∈ K) ∧ IsPure K d := by
  constructor
  · intro h
    have hne := h.nonempty
    refine ⟨let ⟨σ⟩ := hne; ⟨σ.1, σ.2⟩, isPure_iff.2 fun σ hσ => ?_⟩
    obtain ⟨C, hCm, hσC⟩ :=
      (IsChain.singleton (r := (· ≤ ·)) (a := (⟨σ, hσ⟩ : Face K))).exists_maxChain
    obtain ⟨τ, hτC, hτ, hc⟩ := exists_card_eq_of_isMaxChain hCm (h.finite hCm)
    refine ⟨τ.1, τ.2, ?_, by rw [← hc, h _ hCm]⟩
    rcases hCm.isChain.total (hσC rfl) hτC with h1 | h1
    · exact h1
    · exact hτ.2 hσ h1
  · rintro ⟨⟨σ, hσ⟩, h⟩ C hC
    have : Nonempty (Face K) := ⟨⟨σ, hσ⟩⟩
    have hfin : C.Finite := by
      refine Finite.of_finite_image (f := fun σ : Face K => σ.1.card)
        ((finite_Iic (d + 1)).subset ?_) fun σ hσ ρ hρ hc => ?_
      · rintro _ ⟨σ, -, rfl⟩
        obtain ⟨τ, -, hle, hτ⟩ := isPure_iff.1 h _ σ.2
        exact (Finset.card_le_card hle).trans hτ.le
      · rcases hC.isChain.total hσ hρ with h1 | h1
        · exact Subtype.ext (Finset.eq_of_subset_of_card_le h1 (le_of_eq hc.symm))
        · exact (Subtype.ext (Finset.eq_of_subset_of_card_le h1 (le_of_eq hc))).symm
    obtain ⟨τ, -, hτ, hc⟩ := exists_card_eq_of_isMaxChain hC hfin
    obtain ⟨ρ, hρ, hle, hρd⟩ := isPure_iff.1 h _ τ.2
    rw [hc, hle.antisymm (hτ.2 hρ hle), hρd]

/-- The face poset of a complex with an additional smallest and an additional greatest element. -/
abbrev FaceLattice (K : PreAbstractSimplicialComplex V) : Type _ := WithBot (WithTop (Face K))

theorem coe_face_le_iff {σ τ : Face K} : ((σ : WithTop (Face K)) : FaceLattice K) ≤
    ((τ : WithTop (Face K)) : FaceLattice K) ↔ σ.1 ⊆ τ.1 :=
  WithBot.coe_le_coe.trans WithTop.coe_le_coe

theorem top_le_coe_face_iff {σ : Face K} : ((⊤ : WithTop (Face K)) : FaceLattice K) ≤
    ((σ : WithTop (Face K)) : FaceLattice K) ↔ False :=
  iff_of_false (fun h => WithTop.not_top_le_coe _ (WithBot.coe_le_coe.1 h)) id

/-- Any two elements of the face lattice have a greatest lower bound. -/
theorem exists_isGLB_faceLattice (a b : FaceLattice K) : ∃ c, IsGLB {a, b} c := by
  classical
  have hle {x y : FaceLattice K} (h : x ≤ y) : ∃ c, IsGLB {x, y} c :=
    ⟨x, by simp [h], fun c hc => hc (by simp)⟩
  induction a using WithBot.recBotCoe with
  | bot => exact hle bot_le
  | coe a =>
  induction b using WithBot.recBotCoe with
  | bot => rw [pair_comm]; exact hle bot_le
  | coe b =>
  induction a using WithTop.recTopCoe with
  | top => rw [pair_comm]; exact hle (WithBot.coe_le_coe.2 le_top)
  | coe σ =>
  induction b using WithTop.recTopCoe with
  | top => exact hle (WithBot.coe_le_coe.2 le_top)
  | coe τ =>
  by_cases h : (σ.1 ∩ τ.1).Nonempty
  · let ρ : Face K := ⟨σ.1 ∩ τ.1, (K.isRelLowerSet_faces σ.2).2 Finset.inter_subset_left h⟩
    refine ⟨((ρ : WithTop (Face K)) : FaceLattice K), ?_, fun c hc => ?_⟩
    · rintro _ (rfl | rfl)
      · exact coe_face_le_iff.2 Finset.inter_subset_left
      · exact coe_face_le_iff.2 Finset.inter_subset_right
    · have h1 := hc (mem_insert _ _)
      have h2 := hc (mem_insert_of_mem _ (mem_singleton _))
      induction c using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe c =>
      induction c using WithTop.recTopCoe with
      | top => exact (top_le_coe_face_iff.1 h1).elim
      | coe c => exact coe_face_le_iff.2 (Finset.subset_inter
          (coe_face_le_iff.1 h1)
          (coe_face_le_iff.1 h2))
  · refine ⟨⊥, fun _ _ => bot_le, fun c hc => ?_⟩
    have h1 := hc (mem_insert _ _)
    have h2 := hc (mem_insert_of_mem _ (mem_singleton _))
    induction c using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe c =>
    induction c using WithTop.recTopCoe with
    | top => exact (top_le_coe_face_iff.1 h1).elim
    | coe c => exact (h ((K.isRelLowerSet_faces c.2).1.mono (Finset.subset_inter
        (coe_face_le_iff.1 h1)
        (coe_face_le_iff.1 h2)))).elim

/-- Any two elements of the face lattice have a least upper bound. -/
theorem exists_isLUB_faceLattice (a b : FaceLattice K) : ∃ c, IsLUB {a, b} c := by
  classical
  have hle {x y : FaceLattice K} (h : x ≤ y) : ∃ c, IsLUB {x, y} c :=
    ⟨y, by simp [h], fun c hc => hc (by simp)⟩
  induction a using WithBot.recBotCoe with
  | bot => exact hle bot_le
  | coe a =>
  induction b using WithBot.recBotCoe with
  | bot => rw [pair_comm]; exact hle bot_le
  | coe b =>
  induction a using WithTop.recTopCoe with
  | top => rw [pair_comm]; exact hle (WithBot.coe_le_coe.2 le_top)
  | coe σ =>
  induction b using WithTop.recTopCoe with
  | top => exact hle (WithBot.coe_le_coe.2 le_top)
  | coe τ =>
  have key (c : FaceLattice K) (hc : c ∈ upperBounds {((σ : WithTop (Face K)) : FaceLattice K),
      ((τ : WithTop (Face K)) : FaceLattice K)}) :
      c = ((⊤ : WithTop (Face K)) : FaceLattice K) ∨
        ∃ ρ : Face K, c = ((ρ : WithTop (Face K)) : FaceLattice K) ∧ σ.1 ∪ τ.1 ⊆ ρ.1 := by
    have h1 := hc (mem_insert _ _)
    have h2 := hc (mem_insert_of_mem _ (mem_singleton _))
    induction c using WithBot.recBotCoe with
    | bot => exact (WithBot.not_coe_le_bot _ h1).elim
    | coe c =>
    induction c using WithTop.recTopCoe with
    | top => exact .inl rfl
    | coe c => exact .inr ⟨c, rfl, Finset.union_subset
        (coe_face_le_iff.1 h1)
        (coe_face_le_iff.1 h2)⟩
  by_cases h : σ.1 ∪ τ.1 ∈ K
  · refine ⟨(((⟨σ.1 ∪ τ.1, h⟩ : Face K) : WithTop (Face K)) : FaceLattice K), ?_, fun c hc => ?_⟩
    · rintro _ (rfl | rfl)
      · exact coe_face_le_iff.2 Finset.subset_union_left
      · exact coe_face_le_iff.2 Finset.subset_union_right
    · rcases key c hc with rfl | ⟨ρ, rfl, hρ⟩
      · exact WithBot.coe_le_coe.2 le_top
      · exact coe_face_le_iff.2 hρ
  · refine ⟨((⊤ : WithTop (Face K)) : FaceLattice K), ?_, fun c hc => ?_⟩
    · rintro _ (rfl | rfl) <;> exact WithBot.coe_le_coe.2 le_top
    · rcases key c hc with rfl | ⟨ρ, rfl, hρ⟩
      · exact le_rfl
      · exact (h ((K.isRelLowerSet_faces ρ.2).2 hρ
          ((K.isRelLowerSet_faces σ.2).1.mono Finset.subset_union_left))).elim

end Faces

end TopComb.SimplicialTopology
