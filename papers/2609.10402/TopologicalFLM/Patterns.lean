module

public import TopologicalFLM.Sign
public import TopologicalFLM.SauerShelah

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Sign
open Finset
variable {I J T : Type*} [Fintype J] [Fintype T] (A : I → J → ℝ)

def bit (t : Bool) : ℝ := if t then 1 else -1
def code (y : Finset T) (i : T) : ℝ := by
  classical exact if i ∈ y then 1 else -1
def patterns (w : T → J) : Finset (Finset T) := by
  classical exact Finset.univ.filter (fun y => ∃ a, ∀ i, A a (w i) = code y i)

omit [Fintype J] in
theorem mem_patterns {w : T → J} {y : Finset T} :
    y ∈ patterns A w ↔ ∃ a, ∀ i, A a (w i) = code y i := by classical simp [patterns]

theorem patterns_vc [DecidableEq T] (w : T → J) : (patterns A w).vcDim ≤ vc A := by
  classical
  apply Finset.sup_le
  intro s hs
  have extn (f : T → Bool) : ∃ a, ∀ i ∈ s, A a (w i) = bit (f i) := by
    obtain ⟨y,hy,he⟩ := (mem_shatterer.mp hs) (filter_subset (fun i => f i = true) s)
    obtain ⟨a,ha⟩ := (mem_patterns A).mp hy
    refine ⟨a,fun i hi => ?_⟩
    have hh : i ∈ y ↔ f i = true := by
      have := congrArg (fun t => i ∈ t) he
      simpa [hi] using this
    rw [ha]
    simp [code, bit, hh]
  have inj : Set.InjOn w (↑s : Set T) := by
    intro i hi j hj he
    by_contra hn
    obtain ⟨a,ha⟩ := extn (fun x => decide (i = x))
    have h := ha i hi
    have h' := ha j hj
    rw [he] at h
    simp [bit,hn] at h h'
    linarith
  have h : Shattered A (s.image w) := by
    intro f
    obtain ⟨a,ha⟩ := extn (f ∘ w)
    refine ⟨a,fun j hj => ?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ha i hi
  exact (card_image_iff.mpr inj).symm.le.trans (dim_le h)

theorem patterns_count (w : T → J) {d : ℕ} (hd : 0 < d) (hd' : vc A ≤ d) (hdk : d ≤ Fintype.card T) :
    ((patterns A w).card : ℝ) ≤ (Real.exp 1 * Fintype.card T / d)^d := by
  classical
  let F := patterns A w
  have hn : F.card ≤ ∑ i ∈ range (d+1), (Fintype.card T).choose i := by
    refine (card_le_card_shatterer F).trans (card_shatterer_le_sum_vcDim.trans ?_)
    apply Finset.sum_le_sum_of_subset
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Iic.mp hi).trans ((patterns_vc A w).trans hd')))
  exact (Nat.cast_le.mpr hn).trans (sum_choose_le_exp_mul_div_pow hd hdk)

theorem patterns_small {d : ℕ} (hd : 0 < d) (hd' : vc A ≤ d) (w : Fin (32*d) → J) :
    (patterns A w).card ≤ 2^(8*d) := by
  have h := patterns_count A w hd hd' (by simp; omega)
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hd.ne')] at h
  have hp : (Real.exp 1 * 32)^d ≤ (2 : ℝ)^(8*d) := by
    rw [pow_mul]; gcongr
    linarith [Real.exp_one_lt_three]
  exact_mod_cast h.trans hp

end Sign

end TopologicalFLM
