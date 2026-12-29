module

public import TopComb.Elser.Contract

/-! # Deletion and contraction for marked sums -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

variable (ha : e ∈ G.e) (hne : G.l e ≠ G.r e)

theorem mass_contract (hd : D ⊆ G.e) (hu : U ⊆ G.v) :
    G.mass (insert e D) U = (G.contract e ha hne).mass D (U.image (G.q e)) := by
  unfold Graph.mass
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun A _ => A.image (G.q e)) (fun W _ => G.pull e W)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A h
    obtain ⟨hs,hu,hc⟩ := mem_filter.mp h
    have hw := mem_powerset.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (image_subset_iff.mpr fun _ h =>
      q_mem ha hne (hw h)),image_mono _ hu,comp_image ha hne hw hc hd⟩
  · intro W h
    obtain ⟨hs,hi,hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      fun _ h => mem_filter.mpr ⟨hu h,hi (mem_image_of_mem _ h)⟩,
      comp_pull ha hne (mem_powerset.mp hs) hc hd⟩
  · intro A h
    exact pull_q (mem_powerset.mp (mem_filter.mp h).1) (mem_filter.mp h).2.2
  · intro W h
    exact q_pull ha hne (mem_powerset.mp (mem_filter.mp h).1)

theorem beta_rec (hu : U ⊆ G.v) :
    G.beta U = (G.del e).beta U + (G.contract e ha hne).beta (U.image (G.q e)) := by
  rw [beta_mass,split_sum ha,beta_mass,beta_mass]
  have hs : (-1:ℤ)^(#(G.contract e ha hne).v+1) = -(-1:ℤ)^(#G.v+1) := by
    rw [show #(G.contract e ha hne).v+1 = #G.v from card_erase_add_one (G.ends e ha).1,
      pow_succ]
    ring
  rw [hs,neg_mul,← sub_eq_add_neg,mul_sub]
  have h : ∀ B ∈ (G.e.erase e).powerset, (-1:ℤ)^#B * G.mass (insert e B) U =
      (-1:ℤ)^#B * (G.contract e ha hne).mass B (U.image (G.q e)) :=
    fun B hB => by rw [mass_contract ha hne ((mem_powerset.mp hB).trans (erase_subset _ _)) hu]
  rw [sum_congr rfl h]
  rfl

/-- Theorem 8.1 of arXiv:1905.11330, the equality in degree zero. -/
theorem monotonicity_zero : G.els 0 = (G.contract e ha hne).els 0 + (G.del e).els 0 := by
  rw [els_zero,els_zero,els_zero,beta_rec ha hne (empty_subset _),image_empty,add_comm]

/-- Theorem 8.1 of arXiv:1905.11330. The signed-sum argument works even
if deleting the edge disconnects the graph. -/
theorem monotonicity (hg : G.Conn) (k : ℕ) :
    (G.contract e ha hne).els k + (G.del e).els k ≤ G.els k := by
  by_cases hk : k = 0
  · subst k
    exact (monotonicity_zero ha hne).ge
  let C := G.contract e ha hne
  let F (f : Fin k → V) := C.beta ((marks f).image (G.q e))
  have he : G.els k = (G.del e).els k + ∑ f ∈ maps k G.v, F f := by
    rw [els_maps,els_maps]
    change _ = (∑ f ∈ maps k G.v, (G.del e).beta (marks f)) + _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ hf => beta_rec ha hne (maps_iff.mp hf)
  rw [he,add_comm]
  apply add_le_add_right
  have he' : C.els k = ∑ f ∈ maps k C.v, F f := by
    rw [els_maps]
    refine sum_congr rfl fun f hf => ?_
    have h : (marks f).image (G.q e) = marks f :=
      (image_congr (g := id) fun x hx => by
        simp [Graph.q,(mem_erase.mp (maps_iff.mp hf hx)).1]).trans image_id
    unfold F
    rw [h]
  change C.els k ≤ _
  rw [he']
  apply sum_le_sum_of_subset_of_nonneg (maps_mono (erase_subset (G.l e) G.v) k)
  intro f hf _
  exact beta_nonneg (contract_conn ha hne hg) ((marks_ne (Nat.pos_of_ne_zero hk) f).image _)
    (image_subset_iff.mpr fun _ h => q_mem ha hne (maps_iff.mp hf h))

end TopComb.Elser
