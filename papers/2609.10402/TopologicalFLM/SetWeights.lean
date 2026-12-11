module

public import TopologicalFLM.LexOpt

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Exchange
open LP
attribute [local instance] Classical.propDecidable
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The nonempty members of the family. -/
structure Family (α : Type*) [DecidableEq α] where
  sets : Finset (Finset α)
  ne : ∀ s ∈ sets, s.Nonempty
  atom : ∀ i, {i} ∈ sets
  sub : ∀ s ∈ sets, ∀ t ⊆ s, t.Nonempty → t ∈ sets
  exchange : ∀ s ∈ sets, ∀ t ∈ sets, Disjoint s t →
    (∃ i ∈ t, insert i s ∈ sets) ∨ (∃ i ∈ s, insert i t ∈ sets)

namespace Family
variable (F : Family α)
abbrev V := ↥F.sets
abbrev Wt := V F → ℝ
def δ (s : Finset α) (i : α) : ℝ := if i ∈ s then 1 else 0
def one (a : F.V) : F.Wt := Pi.single a 1
def M : F.Wt →ₗ[ℝ] (α → ℝ) where
  toFun w i := ∑ a : F.V, w a * δ a.val i
  map_add' _ _ := funext fun _ => by simp [add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by simp [mul_assoc,Finset.mul_sum]
def cost : Obj F.V where
  toFun w := ∑ a : F.V, w a
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]
def objectives : List (Obj F.V) := F.cost :: (Finset.univ : Finset F.V).toList.map LinearMap.proj
abbrev Safe := Best F.M [F.cost]
abbrev Nice := Best F.M F.objectives
abbrev Good (w : F.Wt) := 0 ≤ w ∧ F.Nice (supported w)

theorem safe {s : Set F.V} (h : F.Nice s) : F.Safe s :=
  fun a ha hf => ⟨(h a ha hf).1,fun _ => True.intro⟩

theorem unique {u v : F.Wt} (hu : F.Good u) (hv : F.Good v) (he : F.M u = F.M v) : u = v := by
  have dir (a b : F.Wt) (ha : F.Good a) (hb : F.Good b) (eq : F.M a = F.M b) :
      Asc F.objectives (a-b) := hb.2 _ (by simp [eq]) (fun i hi => sub_nonneg.mpr ((le_of_not_gt hi).trans (ha.1 i)))
  have hb := balanced _ (dir u v hu hv he) (by rw [neg_sub]; exact dir v u hv hu he.symm)
  funext i
  have hm : LinearMap.proj i ∈ F.objectives := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  exact sub_eq_zero.mp (hb _ hm)

omit [Fintype α] in
@[simp] theorem m_one (a : F.V) : F.M (F.one a) = δ a.val := by
  funext i
  simp [M,one,Pi.single_apply,ite_mul]
omit [Fintype α] in
@[simp] theorem cost_one (a : F.V) : F.cost (F.one a) = 1 := by simp [cost,one,Pi.single_apply]
omit [Fintype α] in
theorem one_nn (a : F.V) : 0 ≤ F.one a := fun i => by simp [one,Pi.single_apply]; split_ifs <;> norm_num
omit [Fintype α] in
theorem le_cost (p : F.Wt) (hp : 0 ≤ p) (i : F.V) : p i ≤ F.cost p :=
  Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
omit [Fintype α] in
theorem cost_nn {p : F.Wt} (hp : 0 ≤ p) : 0 ≤ F.cost p := Finset.sum_nonneg fun i _ => hp i
theorem attain' (u : F.Wt) (hu : 0 ≤ u) : ∃ p, F.Good p ∧ F.M p = F.M u := by
  obtain ⟨p,hp,he,h⟩ := attain F.M F.cost ((Finset.univ : Finset F.V).toList.map LinearMap.proj) F.le_cost u hu
  exact ⟨p,⟨hp,h⟩,he⟩

theorem solve (x : α → ℝ) (hx : 0 ≤ x) : ∃ p, F.Good p ∧ F.M p = x := by
  let a (i : α) : F.V := ⟨{i},F.atom i⟩
  let u := ∑ i, x i • F.one (a i)
  obtain ⟨p,hp,he⟩ := F.attain' u (Finset.sum_nonneg (fun i _ => smul_nonneg (hx i) (F.one_nn _)))
  refine ⟨p,hp,he.trans ?_⟩
  simp only [u,map_sum,map_smul,m_one]
  funext j
  simp [a,δ,mul_ite]

omit [Fintype α] in
theorem m_nn {p : F.Wt} (hp : 0 ≤ p) (i : α) : 0 ≤ F.M p i :=
  Finset.sum_nonneg fun a _ => by unfold δ; split_ifs <;> simp [show 0 ≤ p a from hp a]

omit [Fintype α] in
theorem le_m {p : F.Wt} (hp : 0 ≤ p) {a : F.V} {i} (hi : i ∈ a.val) : p a ≤ F.M p i := by
  change p a ≤ ∑ b : F.V, p b * δ b.val i
  have h := Finset.single_le_sum (f := fun b : F.V => p b * δ b.val i) (s := Finset.univ)
    (fun b _ => by unfold δ; split_ifs <;> simp [show 0 ≤ p b from hp b]) (Finset.mem_univ a)
  simpa [δ,hi] using h

omit [Fintype α] in
theorem le_complement {p : F.Wt} (hp : 0 ≤ p) {a : F.V} {i} (hi : i ∉ a.val) :
    p a ≤ F.cost p - F.M p i := by
  change p a ≤ (∑ b : F.V, p b) - ∑ b : F.V, p b * δ b.val i
  rw [← Finset.sum_sub_distrib]
  have h := Finset.single_le_sum (f := fun b : F.V => p b - p b * δ b.val i) (s := Finset.univ)
    (fun b _ => by unfold δ; split_ifs <;> simp [show 0 ≤ p b from hp b]) (Finset.mem_univ a)
  simpa [δ,hi] using h

theorem singleton (a : F.V) : F.Nice {a} := by
  obtain ⟨p,hp,he⟩ := F.attain' (F.one a) (F.one_nn a)
  have hh := (hp.2 (F.one a - p) (by rw [map_sub,he,sub_self])
    (fun j hj => sub_nonneg.mpr ((le_of_not_gt hj).trans (F.one_nn a j)))).1
  rw [map_sub,cost_one] at hh
  rw [m_one] at he
  obtain ⟨i,hi⟩ := F.ne _ a.property
  have nz : ∃ b, 0 < p b := by
    by_contra! hn
    have hz : p = 0 := le_antisymm hn hp.1
    simpa [hz,δ,hi] using congrFun he i
  obtain ⟨b,hb⟩ := nz
  have eq : b = a := by
    apply Subtype.ext
    ext j
    constructor
    · intro hj
      by_contra h
      have := F.le_m hp.1 hj
      rw [he] at this
      simp only [δ,h,ite_false] at this
      linarith
    · intro hj
      by_contra h
      have := F.le_complement hp.1 h
      rw [he] at this
      simp only [δ,hj,ite_true] at this
      linarith
  exact hp.2.sub (singleton_subset_iff.mpr (eq ▸ hb))

end Family
end Exchange

end TopologicalFLM
