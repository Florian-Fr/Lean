module

public import TopologicalFLM.MaxSupport
public import TopologicalFLM.Polytopes
public import Mathlib.Analysis.Convex.Strict.Extreme

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Ball
open Module Metric Signed Examples
variable {X J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (u : J → X)

def signed : Label J → X := Sum.elim u (fun j => -u j)
omit [NormedSpace ℝ X] in
theorem signed_flip (i : Label J) : signed u (flip J i) = -signed u i := by cases i <;> simp [signed]
def PolyBall := convexHull ℝ (range (signed u)) = closedBall 0 1
def Good (f : Dual ℝ X) := ∀ j, |f (u j)| ≤ 1
theorem Good.signed_le {f : Dual ℝ X} (hf : Good u f) (i : Label J) : f (signed u i) ≤ 1 := by
  cases i with
  | inl j => exact (le_abs_self _).trans (hf j)
  | inr j => simpa [signed] using (neg_le_abs (f (u j))).trans (hf j)

theorem PolyBall.unit (h : PolyBall u) (i : Label J) : ‖signed u i‖ ≤ 1 := by
  have hh : signed u i ∈ closedBall 0 1 := h ▸ subset_convexHull ℝ _ (mem_range_self i)
  simpa using hh

theorem PolyBall.eval_le (h : PolyBall u) {f : Dual ℝ X} (hf : Good u f) (x : X) : f x ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  have hm : ‖x‖⁻¹ • x ∈ convexHull ℝ (range (signed u)) := by
    rw [h]; simp [norm_smul,hp.ne']
  have he := hull_le (S := range (signed u)) f 1 (fun _ ⟨j,hj⟩ => hj ▸ hf.signed_le u j) _ hm
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ hp,mul_one] at he
  exact he

theorem separates (h : PolyBall u) (f : Dual ℝ X) (hf : ∀ i, f (u i) = 0) : f = 0 := by
  have hz : ∀ i, f (signed u i) = 0 := by rintro (i|i) <;> simp [signed,hf]
  have hsub : convexHull ℝ (range (signed u)) ⊆ (f.ker : Set X) :=
    convexHull_min (by rintro _ ⟨i,rfl⟩; exact hz i) f.ker.convex
  rw [h] at hsub
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hm : ‖x‖⁻¹ • x ∈ closedBall 0 1 := by simp [norm_smul,hx]
  have hh : f (‖x‖⁻¹ • x) = 0 := hsub hm
  simpa [hx] using hh

variable [Fintype J]
def active (f : Dual ℝ X) : Finset (Label J) := Finset.univ.filter (fun j => f (signed u j) = 1)
theorem mem_active (f : Dual ℝ X) (j : Label J) : j ∈ active u f ↔ f (signed u j) = 1 := by simp [active]

/-- A facet is a maximal exposed support on the finite list of signed generators.
Different supporting functionals inducing the same support describe the same row pattern. -/
def Facet := {f : Dual ℝ X // Good u f ∧ ∀ g, Good u g → active u f ⊆ active u g → active u g ⊆ active u f}

theorem extend {f : Dual ℝ X} (hf : Good u f) : ∃ g : Facet u, active u f ⊆ active u g.val := by
  classical
  let F := Finset.univ.filter (fun T => ∃ g, Good u g ∧ active u g = T ∧ active u f ⊆ T)
  have mem (g : Dual ℝ X) (hg : Good u g) (hfg : active u f ⊆ active u g) : active u g ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hg,rfl,hfg⟩
  obtain ⟨T,hT,hm⟩ := Finset.exists_max_image F Finset.card ⟨_,mem f hf (by rfl)⟩
  obtain ⟨g,hg,rfl,hfg⟩ := (Finset.mem_filter.mp hT).2
  exact ⟨⟨g,hg,fun q hq h => (Finset.eq_of_subset_of_card_le h (hm _ (mem _ hq (hfg.trans h)))).ge⟩,hfg⟩

def incidence (f : Facet u) (j : J) := f.val (u j)

theorem hit (f : Facet u) (i : Label J) :
    Sign.hit (incidence u) (.inl f) i ↔ i ∈ active u f.val := by
  rcases i with i|i <;> simp [mem_active,Sign.hit,Sign.val,incidence,signed]

variable [Nonempty J] [FiniteDimensional ℝ X] {d : ℕ}

theorem coindex (h : PolyBall u) (hd : finrank ℝ X = d+1) : CoindexGE (Sign.neg (incidence u)) d := by
  classical
  let e : EuclideanSpace ℝ (Fin (d+1)) ≃ₗ[ℝ] Dual ℝ X := LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  let b := fun i (x : Sphere d) => e x.val (signed u i)
  apply Sign.coindex_of_max _ b
  · intro i
    exact ((Dual.eval ℝ X (signed u i)).comp e.toLinearMap).continuous_of_finiteDimensional.comp continuous_subtype_val
  · intro i x; change e (-x.val) (signed u (flip J i)) = _
    rw [signed_flip,map_neg,map_neg]; simp [b]
  intro x
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => b i x) Finset.univ_nonempty
  let r := b j x
  have bound (i : J) : |e x.val (u i)| ≤ r := by
    have ha := hm (.inl i) (Finset.mem_univ _)
    have hb := hm (.inr i) (Finset.mem_univ _)
    change e x.val (-u i) ≤ r at hb
    exact abs_le.mpr ⟨by rw [map_neg] at hb; linarith,ha⟩
  have hp : 0 < r := by
    by_contra! hn
    have H := separates u h (e x.val) (fun i => abs_nonpos_iff.mp ((bound i).trans hn))
    have hx := e.map_eq_zero_iff.mp H
    simpa [hx] using x.property
  let f := r⁻¹ • e x.val
  have hf : Good u f := by
    intro i
    change |r⁻¹ * e x.val (u i)| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact bound i
  obtain ⟨g,hg⟩ := extend u hf
  refine ⟨.inl g,fun i hi => (hit u g i).mpr (hg ((mem_active u f i).mpr ?_))⟩
  change r⁻¹ * b i x = 1
  rw [show b i x = r from le_antisymm (hm _ (Finset.mem_univ _)) (hi j),inv_mul_cancel₀ hp.ne']

omit [Nonempty J] in
theorem indexLE_dimension (hd : finrank ℝ X = d+1) : IndexLE (Sign.neg (incidence u)) d := by
  let e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d+1)) := LinearEquiv.ofFinrankEq _ _ (by simp [hd])
  let P := Sign.points (incidence u)
  let f : C(P,X) := ⟨fun x => ∑ i, x.val i • signed u i,
    (show Continuous (fun x : Label J → ℝ => ∑ i, x i • signed u i) by fun_prop).comp continuous_subtype_val⟩
  apply indexLE_of_nonzero (⟨e ∘ f,e.toLinearMap.continuous_of_finiteDimensional.comp f.continuous⟩)
  · intro x hz
    have hz' := e.map_eq_zero_iff.mp hz
    obtain ⟨a,ha⟩ := x.property.2
    let g : Dual ℝ X := Sum.elim (fun q : Facet u => q.val) (fun q => -q.val) a
    have hv (i) (hi : x.val i ≠ 0) : g (signed u i) = 1 := by
      specialize ha i hi
      rcases a with a|a <;> rcases i with i|i <;> simpa [g,signed,Sign.hit,Sign.val,incidence] using ha
    have he : g (f x) = 1 := by
      change g (∑ i, x.val i • signed u i) = 1
      rw [map_sum,← x.property.1.2]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : x.val i = 0
      · simp [hi]
      · simp [hv i hi]
    rw [hz',map_zero] at he
    exact zero_ne_one he
  · intro x
    change e (∑ i, x.val (flip J i) • signed u i) = -e (∑ i, x.val i • signed u i)
    rw [← Equiv.sum_comp (flip J) (fun i => x.val (flip J i) • signed u i)]
    simp only [twice,signed_flip,smul_neg,Finset.sum_neg_distrib,map_neg]

/-- The index identity of Lemma 35. -/
theorem facet_index (h : PolyBall u) (hd : finrank ℝ X = d+1) :
    index (Sign.neg (incidence u)) = ↑(d : ℝ) :=
  le_antisymm ((indexLE_dimension u hd).index_le le_rfl) (coindex u h hd).le_index
end Ball

end TopologicalFLM
