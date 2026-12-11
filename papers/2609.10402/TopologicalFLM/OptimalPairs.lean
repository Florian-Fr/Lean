module

public import TopologicalFLM.Intersecting

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace Exchange.Family
open LP
variable {α : Type*} [Fintype α] [DecidableEq α] (F : Family α)
def Apart (s t : Set F.V) := ∀ a ∈ s, ∀ b ∈ t, Disjoint a.val b.val
def Valid (s t : Set F.V) := F.Nice s ∧ F.Nice t ∧ F.Apart s t
theorem Valid.sub {s t u v : Set F.V} (h : F.Valid s t) (hu : u ⊆ s) (hv : v ⊆ t) : F.Valid u v :=
  ⟨h.1.sub hu,h.2.1.sub hv,fun a ha b hb => h.2.2 a (hu ha) b (hv hb)⟩
theorem Valid.swap {s t : Set F.V} (h : F.Valid s t) : F.Valid t s :=
  ⟨h.2.1,h.1,fun a ha b hb => (h.2.2 b hb a ha).symm⟩
theorem Valid.excl {s t : Set F.V} (h : F.Valid s t) {i : F.V} (hi : i ∈ s) : i ∉ t := by
  obtain ⟨j,hj⟩ := F.ne _ i.property
  exact fun hh => Finset.disjoint_left.mp (h.2.2 _ hi _ hh) hj hj

abbrev Duo := F.Wt × F.Wt
def OK (w : F.Duo) := 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ F.Valid (supported w.1) (supported w.2)
def output (w : F.Duo) := F.M w.1 - F.M w.2
def unsigned (w : F.Duo) := w.1+w.2
def mass (w : F.Duo) := F.cost (F.unsigned w)
theorem OK.swap {w : F.Duo} (h : F.OK w) : F.OK w.swap := ⟨h.2.1,h.1,h.2.2.swap F⟩
omit [Fintype α] in
@[simp] theorem output_swap (w : F.Duo) : F.output w.swap = -F.output w := by simp [output]
omit [Fintype α] in
@[simp] theorem unsigned_swap (w : F.Duo) : F.unsigned w.swap = F.unsigned w := add_comm _ _
omit [Fintype α] in
@[simp] theorem mass_swap (w : F.Duo) : F.mass w.swap = F.mass w := by simp [mass]
theorem OK.scale {w : F.Duo} (h : F.OK w) (r : ℝ) (hr : 0 ≤ r) : F.OK (r • w) := by
  have sub (p : F.Wt) : supported (r • p) ⊆ supported p := fun i hi => pos_of_mul_pos_right hi hr
  exact ⟨smul_nonneg hr h.1,smul_nonneg hr h.2.1,h.2.2.sub F (sub _) (sub _)⟩
omit [Fintype α] in
@[simp] theorem output_scale (w : F.Duo) (r : ℝ) : F.output (r • w) = r • F.output w := by simp [output,smul_sub]
omit [Fintype α] in
@[simp] theorem mass_scale (w : F.Duo) (r : ℝ) : F.mass (r • w) = r * F.mass w := by
  simp [mass,unsigned,← smul_add]

theorem onto (x : α → ℝ) : ∃ w : F.Duo, F.OK w ∧ F.output w = x := by
  obtain ⟨p,hp,he⟩ := F.solve (fun i => max 0 (x i)) (fun _ => le_max_left _ _)
  obtain ⟨q,hq,he'⟩ := F.solve (fun i => max 0 (-x i)) (fun _ => le_max_left _ _)
  refine ⟨(p,q),⟨hp.1,hq.1,hp.2,hq.2,?_⟩,?_⟩
  · intro a ha b hb
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h := lt_of_lt_of_le ha (F.le_m hp.1 hi)
    have h' := lt_of_lt_of_le hb (F.le_m hq.1 hj)
    rw [he] at h
    rw [he'] at h'
    simp at h h'
    linarith
  funext i
  simp only [output,Pi.sub_apply,he,he']
  grind

theorem pos_output {w : F.Duo} (h : F.OK w) (i : α) : F.M w.1 i = max 0 (F.output w i) := by
  have h1 := F.m_nn h.1 i
  have h2 := F.m_nn h.2.1 i
  change F.M w.1 i = max 0 (F.M w.1 i - F.M w.2 i)
  rcases h1.eq_or_lt with e|hp
  · rw [← e,max_eq_left (by linarith)]
  have ha : ∃ a : F.V, 0 < w.1 a ∧ i ∈ a.val := by
    by_contra! hn
    have he : F.M w.1 i ≤ 0 := by
      apply Finset.sum_nonpos
      intro b _
      by_cases hb : 0 < w.1 b
      · simp [δ,hn b hb]
      · unfold δ; split_ifs <;> simp [le_of_not_gt hb]
    linarith
  obtain ⟨a,ha,hi⟩ := ha
  have hz : F.M w.2 i = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    rcases (show 0 ≤ w.2 b from h.2.1 b).eq_or_lt with e|hb
    · simp [← e]
    have nh := Finset.disjoint_left.mp (h.2.2.2.2 a ha b hb) hi
    simp [δ,nh]
  simp [hz,hp.le]

theorem output_inj {w z : F.Duo} (h : F.OK w) (h' : F.OK z) (e : F.output w = F.output z) : w = z := by
  have aux (a b : F.Duo) (ha : F.OK a) (hb : F.OK b) (he : F.output a = F.output b) : a.1 = b.1 :=
    F.unique ⟨ha.1,ha.2.2.1⟩ ⟨hb.1,hb.2.2.1⟩ (funext fun i => by rw [F.pos_output ha,F.pos_output hb,he])
  exact Prod.ext (aux w z h h' e) (aux _ _ (h.swap F) (h'.swap F) (by simp [e]))

theorem mass_pos {w : F.Duo} (h : F.OK w) (hn : F.output w ≠ 0) : 0 < F.mass w := by
  by_contra! hh
  have eq (i) : w.1 i = 0 ∧ w.2 i = 0 := by
    have he := (F.le_cost _ (add_nonneg h.1 h.2.1) i).trans hh
    change w.1 i + w.2 i ≤ 0 at he
    have h1 : 0 ≤ w.1 i := h.1 i
    have h2 : 0 ≤ w.2 i := h.2.1 i
    constructor <;> linarith
  exact hn (by simp [output,show w.1 = 0 from funext (fun i => (eq i).1),show w.2 = 0 from funext (fun i => (eq i).2)])

def Full (w : F.Duo) := F.OK w ∧ F.mass w = 1
theorem Full.swap {w : F.Duo} (h : F.Full w) : F.Full w.swap := ⟨h.1.swap F,by simpa using h.2⟩
theorem Full.nonzero {w : F.Duo} (h : F.Full w) : F.output w ≠ 0 := by
  intro hz
  have e := F.output_inj h.1 (h.1.scale F 0 le_rfl) (by rw [output_scale,hz,smul_zero])
  have he := congrArg F.mass e
  rw [mass_scale,h.2] at he
  norm_num at he

theorem by_anchor {w z : F.Duo} (h : F.OK w) (hh : F.OK z) (he : F.unsigned w = F.unsigned z)
    {a : F.V} (ha : 0 < w.1 a) (ha' : 0 < z.1 a) : w = z := by
  have formula (t : F.Duo) (ht : F.OK t) (hat : 0 < t.1 a) (b : F.V) :
      t.1 b = if Disjoint a.val b.val then 0 else F.unsigned t b := by
    split_ifs with hd
    · apply le_antisymm _ (ht.1 b)
      apply le_of_not_gt
      intro hb
      exact F.intersects a b ((F.safe ht.2.2.1).sub (pair_subset_iff.mpr ⟨hat,hb⟩)) hd
    · have hz : t.2 b = 0 := le_antisymm (le_of_not_gt (fun hb => hd (ht.2.2.2.2 _ hat _ hb))) (ht.2.1 b)
      simp [unsigned,hz]
  have eq : w.1 = z.1 := funext fun b => by rw [formula w h ha,formula z hh ha',he]
  unfold unsigned at he
  rw [eq] at he
  exact Prod.ext eq (add_left_cancel he)

theorem unsigned_inj {w z : F.Duo} (h : F.Full w) (h' : F.Full z) (e : F.unsigned w = F.unsigned z) :
    w = z ∨ w = z.swap := by
  have ex : ∃ a, 0 < F.unsigned w a := by
    by_contra! hn
    have hm : F.mass w ≤ 0 := Finset.sum_nonpos fun i _ => hn i
    linarith [h.2]
  obtain ⟨a,ha⟩ := ex
  have one (t : F.Duo) (ht : 0 < F.unsigned t a) : 0 < t.1 a ∨ 0 < t.2 a := by
    change 0 < t.1 a + t.2 a at ht
    by_contra! hh
    linarith [hh.1,hh.2]
  rcases one w ha with hw|hw <;> rcases one z (e ▸ ha) with hz|hz
  · exact Or.inl (F.by_anchor h.1 h'.1 e hw hz)
  · exact Or.inr (F.by_anchor h.1 (h'.1.swap F) (by simp [e]) hw hz)
  · exact Or.inr (F.by_anchor h'.1 (h.1.swap F) (by simp [e]) hz hw |> congrArg Prod.swap |>.symm)
  · exact Or.inl (congrArg Prod.swap (F.by_anchor (h.1.swap F) (h'.1.swap F) (by simp [e]) hw hz))

end Exchange.Family

end TopologicalFLM
