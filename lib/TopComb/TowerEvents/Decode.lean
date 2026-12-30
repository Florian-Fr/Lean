module

public import TopComb.TowerEvents.Code

/-!
# Reading the two lists

For a finite poset the number of grades bounds the length of any chain.
This gives a termination bound for the predecessor recursion in
Proposition 4 of arXiv:2505.08755 and for the composite of edge events.
-/

@[expose] public section

noncomputable section

open TopComb.PosetTowers Finset
open scoped Classical

universe u v

namespace TopComb.TowerEvents

variable {P : Type u} [PartialOrder P] {α : Type v}
    {V : P → Type u} [∀ x, LinearOrder (V x)]
    (T : Tower V) (lab : ∀ x, V x ↪ α)

variable [Finite P] [∀ x, Finite (V x)]

namespace Code

variable (D : Code P α)

/-- List of simplices born at one grade. -/
def atGrade (x : P) := (D.S.filter (fun p => p.1 = x)).image Prod.snd

omit [Finite P] [PartialOrder P] in
theorem mem_atGrade {x : P} {σ : Finset α} : σ ∈ D.atGrade x ↔ (x,σ) ∈ D.S := by
  constructor
  · intro h
    obtain ⟨⟨y,τ⟩,hy,he⟩ := mem_image.mp h
    simp only [mem_filter] at hy
    obtain ⟨h',rfl⟩ := hy
    exact he ▸ h'
  exact fun h => mem_image.mpr ⟨(x,σ),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

/-- Iterate the rule for reconstructing simplices from Hasse predecessors. -/
def scan : ℕ → P → Finset (Finset α)
  | 0, x => D.atGrade x
  | n+1, x => D.atGrade x ∪
      (((Set.toFinite {y | y ⋖ x}).toFinset).biUnion fun y =>
        (scan n y).image (Finset.image (D.step y x)))

/-- Simplex list at a grade, including simplices inherited from lower grades. -/
def atNode (x : P) := D.scan (Nat.card P) x

/-- Move a label towards the target grade along a saturated chain. -/
def follow : ℕ → P → P → α → α
  | 0, _, _, a => a
  | n+1, x, y, a =>
      if h : x < y then
        let t := (exists_le_covBy_of_lt h).choose
        D.step t y (follow n x t a)
      else a

/-- The label of a vertex after the transition. -/
def transport (x y : P) := D.follow (Nat.card P) x y

end Code

variable {x y : P}

omit [Finite P] [∀ x, Finite (V x)] in
/-- The induction step at a simplex already present through an incoming map. -/
theorem earlier {σ : Finset (V x)} (hσ : σ ∈ T.K x) (hn : ¬ Born T x σ) :
    ∃ y, ∃ h : y ⋖ x, ∃ τ ∈ T.K y, τ.image (T.transition h.le) = σ := by
  simp only [Born,hσ,true_and,not_forall,not_not] at hn
  obtain ⟨y,g,τ,hτ,he⟩ := hn
  exact ⟨y,g,τ,hτ,he⟩

theorem scan_eq (n : ℕ) (x : P) (hx : (Set.Iio x).ncard < n) :
    ((encode T lab).scan n x : Set (Finset α)) = faces T lab x := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    ext σ
    simp only [mem_coe,Code.scan,mem_union,Code.mem_atGrade,mem_generators,
      mem_biUnion,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,mem_image]
    constructor
    · rintro (⟨τ,hτ,rfl⟩ | ⟨y,h,τ,hτ,rfl⟩)
      · exact ⟨_,hτ.1,rfl⟩
      have hy := Set.ncard_lt_ncard (Set.Iio_ssubset_Iio h.lt)
      change τ ∈ ((encode T lab).scan n y : Set (Finset α)) at hτ
      rw [ih y (by omega)] at hτ
      obtain ⟨ρ,hρ,rfl⟩ := hτ
      exact ⟨_,(T.transition h.le).map_face hρ,(image_step T lab h ρ).symm⟩
    · rintro ⟨τ,hτ,rfl⟩
      by_cases hb : Born T x τ
      · exact .inl ⟨_,hb,rfl⟩
      obtain ⟨y,h,ρ,hρ,rfl⟩ := earlier T hτ hb
      have hy := Set.ncard_lt_ncard (Set.Iio_ssubset_Iio h.lt)
      refine .inr ⟨y,h,_,?_,image_step T lab h ρ⟩
      rw [← mem_coe,ih y (by omega)]
      exact ⟨_,hρ,rfl⟩

theorem height_lt (x : P) : (Set.Iio x).ncard < Nat.card P := by
  rw [← Set.ncard_univ]
  exact Set.ncard_lt_ncard ⟨Set.subset_univ _,fun h => lt_irrefl x (h (Set.mem_univ x))⟩

/-- Proposition 4, recovery of all simplices at every grade. -/
theorem reconstruct (x : P) :
    ((encode T lab).atNode x : Set (Finset α)) = faces T lab x :=
  scan_eq T lab _ x (height_lt x)

theorem follow_eq (n : ℕ) (h : x ≤ y) (hy : (Set.Iio y).ncard < n) (v : V x) :
    (encode T lab).follow n x y (lab x v) = lab y (T.transition h v) := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    rw [Code.follow]
    split
    next e =>
      obtain ⟨hs,ht⟩ := (exists_le_covBy_of_lt e).choose_spec
      have hm := Set.ncard_lt_ncard (Set.Iio_ssubset_Iio ht.lt)
      dsimp only
      rw [ih hs (by omega),step_eq T lab ht,T.trans hs ht.le]
      simp
    next e =>
      obtain rfl := h.eq_or_lt.resolve_right e
      rw [T.refl]
      simp

/-- Proposition 4, recovery of every simplicial map on vertices. -/
theorem transport_eq (h : x ≤ y) (v : V x) :
    (encode T lab).transport x y (lab x v) = lab y (T.transition h v) :=
  follow_eq T lab _ h (height_lt y) v

end TopComb.TowerEvents
