module

public import TopologicalFLM.Flag
public import TopologicalFLM.Carrier

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM

namespace Flag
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

namespace Signed
variable {I : Type*}
abbrev Label (I : Type*) := I ⊕ I
abbrev flip (I : Type*) := Equiv.sumComm I I
abbrev base : Label I → I := Sum.elim id id
theorem twice (i : Label I) : flip I (flip I i) = i := by cases i <;> rfl
instance [Nonempty I] : Nontrivial (Label I) :=
  ⟨Sum.inl (Classical.arbitrary I),Sum.inr (Classical.arbitrary I),by simp⟩

variable {X : Type*} {τ : X → X}
def family (S : I → Set X) (τ : X → X) : Label I → Set X := Sum.elim S (fun i => τ ⁻¹' S i)
theorem sheet (S : I → Set X) (hi : Function.Involutive τ) (i : Label I) (x : X) :
    τ x ∈ family S τ (flip I i) ↔ x ∈ family S τ i := by
  cases i <;> simp [family, hi x]

def Meets (S : I → Set X) (τ : X → X) (i j : Label I) :=
  ∃ x, x ∈ family S τ i ∧ x ∈ family S τ j

def data (S : I → Set X) (hi : Function.Involutive τ) (h : ∀ i x, x ∈ S i → τ x ∉ S i) :
    Flag.Data (Label I) where
  R := Meets S τ
  s := flip I
  ss := twice
  symm := fun _ _ ⟨x,a,b⟩ => ⟨x,b,a⟩
  swap := by
    intro i j
    have he (i j : Label I) (hh : Meets S τ i j) : Meets S τ (flip I i) (flip I j) := by
      obtain ⟨x,a,b⟩ := hh
      exact ⟨τ x, (sheet S hi i x).mpr a, (sheet S hi j x).mpr b⟩
    constructor <;> intro hh <;> simpa only [twice] using he _ _ hh
  noPair := by rintro (i|i) ⟨x,a,b⟩; exact h _ _ a b; exact h _ _ b a

theorem both {S : I → Set X} (hi : Function.Involutive τ) {i j : Label I}
    (h : Meets S τ i j) (h' : Meets S τ i (flip I j)) :
    (∃ x, x ∈ S (base i) ∧ x ∈ S (base j)) ∧ (∃ y, y ∈ S (base i) ∧ τ y ∈ S (base j)) := by
  obtain ⟨x,a,b⟩ := h
  obtain ⟨y,c,d⟩ := h'
  rcases i with i|i <;> rcases j with j|j
  · exact ⟨⟨x,a,b⟩,⟨y,c,d⟩⟩
  · exact ⟨⟨y,c,d⟩,⟨x,a,b⟩⟩
  · exact ⟨⟨τ y,c,d⟩,⟨τ x,a,by rw [hi]; exact b⟩⟩
  · exact ⟨⟨τ x,a,b⟩,⟨τ y,c,by rw [hi]; exact d⟩⟩

end Signed

end TopologicalFLM
