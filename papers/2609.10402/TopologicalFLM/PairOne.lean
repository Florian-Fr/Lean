module

public import TopologicalFLM.Isometric
public import TopologicalFLM.PairShattering

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Signed
variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype J] (u : J → X)

theorem pair_iff (i j : Label J) :
    Sign.pair (incidence u) i j ↔ ∃ f, Good u f ∧ f (signed u i) = 1 ∧ f (signed u j) = 1 := by
  constructor
  · rintro ⟨a,ha,hb⟩
    cases a with
    | inl f => exact ⟨f.val,f.property.1,(mem_active _ _ _).mp ((hit _ _ _).mp ha),
                          (mem_active _ _ _).mp ((hit _ _ _).mp hb)⟩
    | inr f =>
      have he (i : Label J) (h : Sign.hit (incidence u) (.inr f) i) : (-f.val) (signed u i) = 1 := by
        cases i <;> simpa [Sign.hit,Sign.val,incidence,signed] using h
      exact ⟨-f.val,good_neg _ f.property.1,he i ha,he j hb⟩
  · rintro ⟨f,hf,hi,hj⟩
    obtain ⟨g,hg⟩ := extend _ hf
    exact ⟨.inl g,(hit _ _ _).mpr (hg ((mem_active _ _ _).mpr hi)),(hit _ _ _).mpr (hg ((mem_active _ _ _).mpr hj))⟩

theorem pair_norm (h : PolyBall u) (i j : Label J) :
    Sign.pair (incidence u) i j ↔ ‖signed u i + signed u j‖ = 2 := by
  rw [pair_iff]
  constructor
  · rintro ⟨f,hf,h1,h2⟩
    have hl := h.eval_le u hf (signed u i + signed u j)
    rw [map_add,h1,h2] at hl
    linarith [norm_add_le (signed u i) (signed u j),h.unit u i,h.unit u j]
  · intro he
    obtain ⟨f,hf,hh⟩ := normer u h (signed u i + signed u j)
    rw [map_add,he] at hh
    refine ⟨f,hf,?_⟩
    constructor <;> linarith [hf.signed_le u i,hf.signed_le u j]

theorem pair_one_iff (h : PolyBall u) (i j : J) :
    Sign.pair (incidence u) (.inl i) (.inl j) ∧ Sign.pair (incidence u) (.inl i) (.inr j) ↔
      PairOne (u i) (u j) := by
  constructor
  · rintro ⟨h1,h2⟩ a b
    obtain ⟨f,hf,fi,fj⟩ := (pair_iff _ _ _).mp h1
    obtain ⟨g,hg,gi,gj⟩ := (pair_iff _ _ _).mp h2
    change f (u i) = 1 at fi
    change f (u j) = 1 at fj
    change g (u i) = 1 at gi
    have gj' : g (u j) = -1 := by change g (-u j) = 1 at gj; rw [map_neg] at gj; linarith
    let z := a • u i + b • u j
    have eq1 : f z = a+b := by simp [z,fi,fj]
    have eq2 : g z = a-b := by simp [z,gi,gj',sub_eq_add_neg]
    have hf' := h.eval_le _ (good_neg _ hf) z
    have hg' := h.eval_le _ (good_neg _ hg) z
    change -f z ≤ _ at hf'
    change -g z ≤ _ at hg'
    have hi : ‖u i‖ ≤ 1 := h.unit u (.inl i)
    have hj : ‖u j‖ ≤ 1 := h.unit u (.inl j)
    have hz := norm_add_le (a • u i) (b • u j)
    simp only [norm_smul,Real.norm_eq_abs] at hz
    change ‖z‖ ≤ _ at hz
    change ‖z‖ = _
    apply le_antisymm
    · nlinarith [abs_nonneg a,abs_nonneg b]
    · rcases abs_cases a with ha|ha <;> rcases abs_cases b with hb|hb <;>
        rw [ha.1,hb.1] <;> linarith [h.eval_le _ hf z,h.eval_le _ hg z]
  · intro h'
    rw [pair_norm u h,pair_norm u h]
    constructor
    · have hh := h' 1 1
      norm_num [signed] at hh ⊢
      exact hh
    · have hh := h' 1 (-1)
      norm_num [signed] at hh ⊢
      exact hh

theorem pair_shattered_iff (h : PolyBall u) (hn : ∀ i, ‖u i‖ = 1) (T : Finset J) :
    Sign.PairShattered (incidence u) T ↔ (∀ i ∈ T, ∀ j ∈ T, i ≠ j → PairOne (u i) (u j)) := by
  constructor
  · exact fun he i hi j hj hh => (pair_one_iff _ h i j).mp (he.2 i hi j hj hh)
  refine fun he => ⟨?_,fun i hi j hj hh => (pair_one_iff _ h i j).mpr (he _ hi _ hj hh)⟩
  intro i _
  obtain ⟨f,hf,hi⟩ := normer u h (u i)
  rw [hn] at hi
  obtain ⟨a,ha,_⟩ := (pair_iff u (.inl i) (.inl i)).mpr ⟨f,hf,hi,hi⟩
  exact ⟨a,ha⟩
end Ball

end TopologicalFLM
