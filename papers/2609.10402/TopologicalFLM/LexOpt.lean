module

public import TopologicalFLM.Projective

@[expose] public section

noncomputable section
open Set Topology
namespace TopologicalFLM
open TopComb

namespace LP
variable {L E : Type*} [Fintype L] [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev W (L : Type*) := L → ℝ
abbrev Obj (L : Type*) := W L →ₗ[ℝ] ℝ

/-- A direction does not decrease the list of linear objectives in lexicographic order. -/
def Asc : List (Obj L) → W L → Prop
  | [], _ => True
  | c::cs, h => 0 ≤ c h ∧ (c h = 0 → Asc cs h)

omit [Fintype L] in
theorem asc_zero (cs : List (Obj L)) : Asc cs 0 := by
  induction cs with
  | nil => trivial
  | cons c l ih => simpa [Asc] using ih

omit [Fintype L] in
theorem unscale (cs : List (Obj L)) {t : ℝ} (ht : 0 < t) {h : W L}
    (ha : Asc cs (t • h)) : Asc cs h := by
  induction cs with
  | nil => trivial
  | cons c l ih =>
    simp only [Asc,map_smul,smul_eq_mul] at ha
    exact ⟨nonneg_of_mul_nonneg_right ha.1 ht,fun he => ih (ha.2 (by rw [he,mul_zero]))⟩

omit [Fintype L] in
theorem balanced (cs : List (Obj L)) {h : W L} (hp : Asc cs h) (hm : Asc cs (-h)) :
    ∀ c ∈ cs, c h = 0 := by
  induction cs with
  | nil => simp
  | cons c l ih =>
    have hz : c h = 0 := le_antisymm (by simpa using hm.1) hp.1
    simpa only [List.forall_mem_cons] using ⟨hz,ih (hp.2 hz) (hm.2 (by simp [hz]))⟩

theorem minimum (cs : List (Obj L)) (s : Set (W L)) (hs : IsCompact s) (hn : s.Nonempty) :
    ∃ p ∈ s, ∀ q ∈ s, Asc cs (q-p) := by
  induction cs generalizing s with
  | nil => obtain ⟨p,hp⟩ := hn; exact ⟨p,hp,fun _ _ => True.intro⟩
  | cons c l ih =>
    have hc := c.continuous_of_finiteDimensional
    obtain ⟨a,ha,hm⟩ := hs.exists_isMinOn hn hc.continuousOn
    obtain ⟨p,⟨hp,he⟩,h⟩ := ih (s ∩ {x | c x = c a})
      (hs.inter_right (isClosed_eq hc continuous_const)) ⟨a,ha,rfl⟩
    change c p = c a at he
    refine ⟨p,hp,fun q hq => ?_⟩
    have hq' : c a ≤ c q := hm hq
    simp only [Asc,map_sub,he]
    exact ⟨sub_nonneg.mpr hq',fun e => h q ⟨hq,sub_eq_zero.mp e⟩⟩

def supported (p : W L) := {i | 0 < p i}
def feasible (s : Set L) (h : W L) := ∀ i ∉ s, 0 ≤ h i
def Best (M : W L →ₗ[ℝ] E) (cs : List (Obj L)) (s : Set L) :=
  ∀ h, M h = 0 → feasible s h → Asc cs h

omit [Fintype L] in
theorem Best.sub {M : W L →ₗ[ℝ] E} {cs : List (Obj L)} {s t : Set L} (hb : Best M cs s)
    (h : t ⊆ s) : Best M cs t := fun a ha he => hb a ha (fun i hi => he i (mt (fun hh => h hh) hi))

theorem step {p h : W L} (hp : 0 ≤ p) (hf : feasible (supported p) h) :
    ∃ t : ℝ, 0 < t ∧ 0 ≤ p + t • h := by
  open Filter in
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ p i + t * h i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : 0 < p i
    · have hc : Continuous (fun t : ℝ => p i + t * h i) := by fun_prop
      exact ((continuousAt_const.eventually_lt hc.continuousAt (by simpa using hi)).filter_mono
        nhdsWithin_le_nhds).mono (fun _ z => z.le)
    · exact Filter.Eventually.mono self_mem_nhdsWithin (fun t ht =>
        add_nonneg (hp i) (mul_nonneg ht.le (hf i hi)))
  obtain ⟨t,ht,he⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and ev).exists
  exact ⟨t,ht,he⟩

theorem attain (M : W L →ₗ[ℝ] E) (c : Obj L) (cs : List (Obj L))
    (hc : ∀ p, 0 ≤ p → ∀ i, p i ≤ c p) (a : W L) (ha : 0 ≤ a) :
    ∃ p, 0 ≤ p ∧ M p = M a ∧ Best M (c::cs) (supported p) := by
  let s := {p : W L | 0 ≤ p ∧ M p = M a ∧ c p ≤ c a}
  have hs : IsClosed s := isClosed_Ici.inter
    ((isClosed_eq M.continuous_of_finiteDimensional continuous_const).inter
      (isClosed_le c.continuous_of_finiteDimensional continuous_const))
  have hs' : s ⊆ Icc 0 (fun _ => c a) := fun _ h => ⟨h.1,fun i => (hc _ h.1 i).trans h.2.2⟩
  obtain ⟨p,⟨hp,he,hle⟩,hm⟩ := minimum (c::cs) s (isCompact_Icc.of_isClosed_subset hs hs') ⟨a,ha,rfl,le_rfl⟩
  refine ⟨p,hp,he,fun h hz hf => ?_⟩
  by_cases hh : 0 < c h
  · exact ⟨hh.le,fun e => (hh.ne' e).elim⟩
  obtain ⟨t,ht,hp'⟩ := step hp hf
  have hq : p + t • h ∈ s := ⟨hp',by simp [hz,he],by
    rw [map_add,map_smul,smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hh))).trans hle⟩
  apply unscale _ ht
  simpa using hm _ hq

/-- A zero-cost feasible direction can enlarge the allowable support of a cost minimizer. -/
theorem expand {M : W L →ₗ[ℝ] E} {c : Obj L} {s : Set L} (hb : Best M [c] s) {h : W L}
    (hz : M h = 0) (hc : c h = 0) (hf : feasible s h) : Best M [c] (s ∪ supported h) := by
  classical
  intro g hg he
  obtain ⟨t,ht,hp⟩ := step (p := fun i => max 0 (h i)) (h := fun i => if i ∈ s then 0 else g i)
    (fun _ => le_max_left _ _) (by
      intro i hi
      dsimp only
      split_ifs with hh
      · exact le_rfl
      exact he i (by simp only [mem_union,not_or]; exact ⟨hh,fun hi' => hi (show 0 < max 0 (h i) from lt_max_of_lt_right (show 0 < h i from hi'))⟩))
  have ha := (hb (h+t • g) (by simp [hz,hg]) (by
    intro i hi
    have := hp i
    simpa [hi,max_eq_right (hf i hi)] using this)).1
  simp only [map_add,map_smul,hc,smul_eq_mul,zero_add] at ha
  exact ⟨nonneg_of_mul_nonneg_right ha ht,fun _ => True.intro⟩

end LP

end TopologicalFLM
