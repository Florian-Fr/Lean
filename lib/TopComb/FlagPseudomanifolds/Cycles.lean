module

public import TopComb.FlagPseudomanifolds.Opposite
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Paths avoiding two adjacent vertices in a link

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

omit [Fintype ι] in
private theorem even_arcs (P : Finset ι) (N : ι → Finset ι)
    (h : ∀ x y, y ∈ N x ↔ x ∈ N y) (hn : ∀ x, x ∉ N x)
    (b : ι → ℕ) (hb : Function.Injective b) :
    Even (∑ x ∈ P, #{y ∈ P | y ∈ N x}) := by
  let f (x y) := if y ∈ N x ∧ b x < b y then 1 else 0
  refine ⟨∑ x ∈ P, ∑ y ∈ P, f x y,?_⟩
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold f
  rcases lt_trichotomy (b x) (b y) with he|he|he
  · simp [he,he.not_gt]
  · rw [hb he]
    simp [hn]
  · simp [he,he.not_gt,h y x]

private theorem symmetric_more (K : PreAbstractSimplicialComplex ι) (S : Finset ι)
    {x y : ι} (hx : x ∉ S) (hy : y ∈ more K (insert x S)) :
    x ∈ more K (insert y S) := by
  obtain ⟨hy,h⟩ := mem_more.mp hy
  refine mem_more.mpr ⟨?_,by rwa [insert_comm]⟩
  simp only [mem_insert] at hy ⊢
  grind

/-- Deleting adjacent vertices in a two-regular link leaves a path between
their other neighbors in the same cycle. -/
theorem link_path (h : ClosedFlag K d) (hsize : #S + 2 = d)
    {i j a b : ι} (hj : j ∈ more K S)
    (ha : a ≠ i) (haj : a ≠ j)
    (hi' : more K (insert i S) = {j,b}) (hj' : more K (insert j S) = {i,a}) :
    ∃ p : K.oneSkeleton.Walk a b, p.IsPath ∧
      ∀ z ∈ p.support, z ∈ more K S ∧ z ≠ i ∧ z ≠ j := by
  let N (x) := more K (insert x S)
  let B (x) := x ∈ more K S ∧ x ≠ i ∧ x ≠ j
  let W (x) := ∃ p : K.oneSkeleton.Walk a x, ∀ z ∈ p.support, B z
  let P := univ.filter W
  have hP (x) : x ∈ P ↔ W x := by simp [P]
  have he (x) (y) (hy : y ∈ N x) : y ∈ more K S := by
    obtain ⟨hy,h'⟩ := mem_more.mp hy
    rw [insert_comm] at h'
    exact mem_more.mpr ⟨fun hy' => hy (mem_insert_of_mem hy'),
      down h' (subset_insert _ _) (insert_nonempty _ _)⟩
  have hB (x) (hx : x ∈ P) : B x := by
    obtain ⟨p,hp⟩ := (hP x).mp hx
    exact hp x p.end_mem_support
  have hap : a ∈ P := by
    refine (hP a).mpr ⟨.nil,?_⟩
    have ha' := he j a (by simp [N,hj'])
    simpa [B] using (show B a from ⟨ha',ha,haj⟩)
  suffices b ∈ P by
    obtain ⟨p,hp⟩ := (hP b).mp this
    exact ⟨p.toPath.val,p.toPath.property,fun z hz => hp z (p.support_toPath_subset_support hz)⟩
  by_contra hbp
  let M (x) := if x ∈ P then (N x).filter (· ∈ P) else ∅
  have hm (x y) : y ∈ M x ↔ x ∈ P ∧ y ∈ P ∧ y ∈ N x := by
    by_cases hx : x ∈ P <;> simp [M,hx,and_comm]
  have hm' (x y) : y ∈ M x → x ∈ M y := by
    rw [hm,hm]
    rintro ⟨hx,hy,h'⟩
    exact ⟨hy,hx,symmetric_more K S (mem_more.mp (hB _ hx).1).1 h'⟩
  have heven := even_arcs P M (fun x y => ⟨hm' x y,hm' y x⟩) (by
    intro x hx
    exact (mem_more.mp ((hm x x).mp hx).2.2).1 (mem_insert_self _ _))
    (fun x => (Fintype.equivFin ι x).val) (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  have hN (x) (hx : x ∈ P) :
      #(N x) = #{y ∈ P | y ∈ M x} + if x = a then 1 else 0 := by
    obtain ⟨hx',hxi,hxj⟩ := hB x hx
    have ha' : j ∈ N x ↔ x = a := by
      refine ⟨fun h' => ?_,?_⟩
      · have h'' := symmetric_more K S (mem_more.mp hx').1 h'
        simpa [hj',hxi] using h''
      rintro rfl
      exact symmetric_more K S (mem_more.mp hj).1 (by simp [hj'])
    have hi'' : i ∉ N x := by
      intro h'
      have h'' := symmetric_more K S (mem_more.mp hx').1 h'
      have e : x = b := by simpa [hi',hxj] using h''
      exact hbp (e ▸ hx)
    have eq : (N x).erase j = P.filter (fun y => y ∈ M x) := by
      ext y
      rw [mem_erase,mem_filter,hm]
      refine ⟨fun hy => ?_,fun hy => ⟨(hB y hy.1).2.2,hy.2.2.2⟩⟩
      obtain ⟨p,hp⟩ := (hP x).mp hx
      obtain ⟨hxy,hxy'⟩ := mem_more.mp hy.2
      have hadj : K.oneSkeleton.Adj x y := oneSkeleton_adj.mpr
        ⟨fun eq => hxy (by simp [eq]),pair_mem hxy' (by simp) (by simp)⟩
      have hyP : y ∈ P := by
        refine (hP y).mpr ⟨p.concat hadj,fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hz
        rcases hz with hz|rfl
        · exact hp z hz
        exact ⟨he _ _ hy.2,fun e => hi'' (e ▸ hy.2),hy.1⟩
      exact ⟨hyP,hx,hyP,hy.2⟩
    rw [← eq]
    by_cases h : x = a
    · rw [ite_eq_left h]
      exact (card_erase_add_one (ha'.mpr h)).symm
    simp [h,erase_eq_of_notMem (mt ha'.mp h)]
  have hs : ∑ x ∈ P, #(N x) = ∑ _ ∈ P, 2 := by
    refine sum_congr rfl fun x hx => h.two _ (.inr (mem_more.mp (hB x hx).1).2) ?_
    rw [card_insert_of_notMem (mem_more.mp (hB x hx).1).1]
    omega
  rw [sum_congr rfl hN,sum_add_distrib,sum_ite_eq' P a (fun _ => 1)] at hs
  simp [hap] at hs
  obtain ⟨_,h₀⟩ := heven
  omega

end TopComb.FlagPseudomanifolds
