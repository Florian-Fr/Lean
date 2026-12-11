module

public import TopologicalFLM.Flag
public import TopologicalFLM.Carrier
public import TopComb.Index.Signed

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Flag
open TopComb.FlagComplex
variable {X V : Type*} [TopologicalSpace X] [NormalSpace X] [Fintype V]
variable {τ : C(X,X)}

/-- A cover whose intersections give compatible labels admits equivariant weights. -/
theorem open_bound [Nontrivial V] (G : Data V) (hi : Function.Involutive τ)
    (S : V → Set X) (ho : ∀ i, IsOpen (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    (he : ∀ i x, x ∈ S i → τ x ∈ S (G.s i))
    (hR : ∀ i j x, x ∈ S i → x ∈ S j → G.R i j)
    {k : ℕ} (hk : 0 < k) (hr : RankLE G k) :
    index τ ≤ ↑(4 * (k : ℝ) * Real.log (Fintype.card V)^2 : ℝ) := by
  classical
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
    (s := Set.univ) isClosed_univ S ho (locallyFinite_of_finite _)
    (fun x _ => Set.mem_iUnion.mpr (hc x))
  have hf1 (x : X) : ∑ i, f i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (Set.mem_univ x)
  let w : C(X,V → ℝ) := ⟨fun x i => (f i x + f (G.s i) (τ x))/2, by fun_prop⟩
  have hw (i : V) (x : X) (h : w x i ≠ 0) : x ∈ S i := by
    by_cases ha : f i x = 0
    · have hb : f (G.s i) (τ x) ≠ 0 := by intro hb; apply h; simp [w, ha, hb]
      simpa only [hi x, G.ss i] using he _ _ (hf _ (subset_tsupport _ hb))
    · exact hf _ (subset_tsupport _ ha)
  refine flag_bound G hk hr τ w ?_ ?_ (fun x i j ha hb => hR i j x (hw i x ha) (hw j x hb))
  · intro x
    refine ⟨fun j => div_nonneg (add_nonneg (f.nonneg j x) (f.nonneg _ _)) zero_le_two, ?_⟩
    change (∑ j, (f j x + f (G.s j) (τ x))/2) = 1
    rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp G.s (fun j => f j (τ x)), hf1, hf1]
    norm_num
  · intro x; funext i
    change (f i (τ x) + f (G.s i) (τ (τ x)))/2 = (f (G.s i) x + f (G.s (G.s i)) (τ x))/2
    rw [hi, G.ss, add_comm]

theorem closed_bound [Nontrivial V] (G : Data V) (hi : Function.Involutive τ)
    (S : V → Set X) (ho : ∀ i, IsClosed (S i)) (hc : ∀ x, ∃ i, x ∈ S i)
    (he : ∀ i x, x ∈ S i → τ x ∈ S (G.s i))
    (hR : ∀ i j x, x ∈ S i → x ∈ S j → G.R i j)
    {k : ℕ} (hk : 0 < k) (hr : RankLE G k) :
    index τ ≤ ↑(4 * (k : ℝ) * Real.log (Fintype.card V)^2 : ℝ) := by
  classical
  have sep (i j : V) : ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ S i ⊆ A ∧ S j ⊆ B ∧
      (∀ x, x ∈ A → x ∈ B → G.R i j) := by
    by_cases h : G.R i j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun _ _ _ => h⟩
    obtain ⟨A,B,ha,hb,hia,hjb,hd⟩ := normal_separation (ho i) (ho j)
      (Set.disjoint_left.mpr (fun {x} hx hy => h (hR i j x hx hy)))
    exact ⟨A,B,ha,hb,hia,hjb,fun _ hx hy => (Set.disjoint_left.mp hd hx hy).elim⟩
  choose A B ha hb hia hjb hab using sep
  let U (i : V) := ⋂ j, (A i j ∩ B j i)
  have hopen (i : V) : IsOpen (U i) := isOpen_iInter_of_finite fun j => (ha i j).inter (hb j i)
  have sub (i : V) : S i ⊆ U i := fun _ hx => mem_iInter.mpr fun j => ⟨hia _ _ hx,hjb _ _ hx⟩
  apply open_bound G hi (fun i => U i ∩ τ ⁻¹' U (G.s i))
    (fun i => (hopen i).inter ((hopen _).preimage τ.continuous)) _ _ _ hk hr
  · intro x; obtain ⟨i,hx⟩ := hc x
    exact ⟨i,sub _ hx,sub _ (he _ _ hx)⟩
  · intro i x hx
    exact ⟨hx.2, by simpa only [mem_preimage, hi x, G.ss i] using hx.1⟩
  · intro i j x hx hy
    exact hab i j x (mem_iInter.mp hx.1 j).1 (mem_iInter.mp hy.1 i).2

end Flag

end TopologicalFLM
