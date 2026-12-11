module

public import TopologicalFLM.RadialPolytope

@[expose] public section
noncomputable section
open Set Topology
namespace TopologicalFLM.Radial.Frame
open TopComb

open Ball LP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Frame E)
abbrev Wt := F.V → ℝ
abbrev Duo := F.Wt × F.Wt
def M : F.Wt →ₗ[ℝ] E where
  toFun x := ∑ i, x i • F.u i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,Finset.smul_sum]
def cost : Obj F.V where
  toFun x := ∑ i, x i
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]
def unsigned : F.Duo →ₗ[ℝ] F.Wt := LinearMap.fst ℝ _ _ + LinearMap.snd ℝ _ _
def mass := F.cost.comp F.unsigned
def output := F.M.comp (LinearMap.fst ℝ F.Wt F.Wt) - F.M.comp (LinearMap.snd ℝ _ _)
def objectives := (Finset.univ : Finset F.V).toList.map (LinearMap.proj : F.V → Obj F.V)
def Law (w : F.Duo) := 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ F.mass w = 1
def Lex (s t : Set F.V) := ∀ z : F.Duo, F.mass z = 0 → F.output z = 0 →
  feasible s z.1 → feasible t z.2 → Asc F.objectives (F.unsigned z)
def OnFace (f : Module.Dual ℝ E) (s t : Set F.V) :=
  (∀ i ∈ s, f (F.u i) = 1) ∧ (∀ i ∈ t, f (F.u i) = -1)
def Valid (s t : Set F.V) := F.Lex s t ∧ ∃ f, Good F.u f ∧ F.OnFace f s t
def OK (w : F.Duo) := 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ F.Valid (supported w.1) (supported w.2)
def Full (w : F.Duo) := F.OK w ∧ F.mass w = 1
theorem Full.law {w : F.Duo} (h : F.Full w) : F.Law w := ⟨h.1.1,h.1.2.1,h.2⟩
theorem Valid.sub {s t u v : Set F.V} (h : F.Valid s t) (hu : u ⊆ s) (hv : v ⊆ t) : F.Valid u v := by
  obtain ⟨hh,f,hf,h₁,h₂⟩ := h
  exact ⟨fun z a b c d => hh z a b (fun i hi => c i (mt (fun e => hu e) hi))
    (fun i hi => d i (mt (fun e => hv e) hi)),f,hf,fun i hi => h₁ i (hu hi),fun i hi => h₂ i (hv hi)⟩
@[simp] theorem unsigned_swap (w : F.Duo) : F.unsigned w.swap = F.unsigned w := add_comm _ _
@[simp] theorem mass_swap (w : F.Duo) : F.mass w.swap = F.mass w := congrArg F.cost (F.unsigned_swap w)
@[simp] theorem output_swap (w : F.Duo) : F.output w.swap = -F.output w := (neg_sub _ _).symm
theorem Valid.swap {s t : Set F.V} (h : F.Valid s t) : F.Valid t s := by
  obtain ⟨hh,f,hf,h₁,h₂⟩ := h
  refine ⟨fun z a b c d => ?_,-f,fun i => by simpa using hf i,fun i hi => by simp [h₂ i hi],
    fun i hi => by simp [h₁ i hi]⟩
  rw [← unsigned_swap]
  exact hh z.swap (by simp [a]) (by simp [b]) d c
theorem OK.swap {w : F.Duo} (h : F.OK w) : F.OK w.swap := ⟨h.2.1,h.1,h.2.2.swap F⟩
theorem Full.swap {w : F.Duo} (h : F.Full w) : F.Full w.swap := ⟨h.1.swap F,by simpa using h.2⟩
theorem le_cost (w : F.Wt) (h : 0 ≤ w) (i : F.V) : w i ≤ F.cost w :=
  Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ _)
theorem law_compact : IsCompact {w | F.Law w} := by
  apply (isCompact_Icc (a := (0 : F.Duo)) (b := (1,1))).of_isClosed_subset
    ((isClosed_Ici.preimage continuous_fst).inter ((isClosed_Ici.preimage continuous_snd).inter
      (isClosed_eq F.mass.continuous_of_finiteDimensional continuous_const)))
  rintro w ⟨hp,hq,he⟩
  have hh (i) : w.1 i + w.2 i ≤ 1 := (F.le_cost _ (add_nonneg hp hq) i).trans_eq he
  exact ⟨⟨hp,hq⟩,fun i => (le_add_of_nonneg_right (hq i)).trans (hh i),
    fun i => (le_add_of_nonneg_left (hp i)).trans (hh i)⟩
theorem represent {x : E} (hx : x ∈ convexHull ℝ (range (signed F.u))) :
    ∃ w, F.Law w ∧ F.output w = x := by
  classical
  let s := {x : E | ∃ w, F.Law w ∧ F.output w = x}
  have h : Convex ℝ s := by
    rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb he
    exact ⟨a • w + b • z,⟨add_nonneg (smul_nonneg ha hw.1) (smul_nonneg hb hz.1),
      add_nonneg (smul_nonneg ha hw.2.1) (smul_nonneg hb hz.2.1),by simp [hw.2.2,hz.2.2,he]⟩,by simp⟩
  have single (i : F.V) : F.u i ∈ s := by
    let v : F.Wt := Pi.single i 1
    have pos : 0 ≤ v := by intro j; simp [v,Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨(v,0),⟨pos,le_rfl,?_⟩,?_⟩
    · change F.cost (v+0) = 1; simp [cost,v,Pi.single_apply]
    · change F.M v - F.M 0 = _; simp [M,v,Pi.single_apply,ite_smul]
  refine convexHull_min ?_ h hx
  rintro _ ⟨(i|i),rfl⟩
  · exact single i
  obtain ⟨w,⟨hp,hq,he⟩,hw⟩ := single i
  exact ⟨w.swap,⟨hq,hp,by simp [he]⟩,by simp [signed,hw]⟩

theorem optimal {x : E} (hx : x ∈ convexHull ℝ (range (signed F.u))) :
    ∃ w, F.Law w ∧ F.output w = x ∧ F.Lex (supported w.1) (supported w.2) := by
  let s := {w | F.Law w ∧ F.output w = x}
  have hc : IsCompact s := F.law_compact.inter_right (isClosed_eq F.output.continuous_of_finiteDimensional continuous_const)
  have hn : s.Nonempty := F.represent hx
  obtain ⟨_,⟨w,⟨hw,he⟩,rfl⟩,hh⟩ := minimum F.objectives (F.unsigned '' s)
    (hc.image F.unsigned.continuous_of_finiteDimensional) (hn.image _)
  refine ⟨w,hw,he,fun z a b c d => ?_⟩
  let p := Sum.elim w.1 w.2
  let v := Sum.elim z.1 z.2
  obtain ⟨t,ht,hp⟩ := step (p := p) (h := v) (by rintro (i|i); exact hw.1 i; exact hw.2.1 i)
    (by rintro (i|i); exact c i; exact d i)
  have hmem : w + t • z ∈ s := ⟨⟨fun i => hp (.inl i),fun i => hp (.inr i),by simp [hw.2.2,a]⟩,by simp [he,b]⟩
  apply unscale _ ht
  simpa using hh _ (mem_image_of_mem _ hmem)

theorem half (f : Module.Dual ℝ E) (hf : Good F.u f) (p : F.Wt) (hp : 0 ≤ p) :
    f (F.M p) ≤ F.cost p ∧ (f (F.M p) = F.cost p ↔ ∀ i ∈ supported p, f (F.u i) = 1) := by
  have le (i : F.V) (_ : i ∈ Finset.univ) : p i * f (F.u i) ≤ p i :=
    mul_le_of_le_one_right (hp i) ((le_abs_self _).trans (hf i))
  change f (∑ i, p i • F.u i) ≤ ∑ i, p i ∧ (f (∑ i, p i • F.u i) = ∑ i, p i ↔ _)
  simp only [map_sum,map_smul,smul_eq_mul]
  refine ⟨Finset.sum_le_sum le,?_⟩
  rw [Finset.sum_eq_sum_iff_of_le le]
  constructor
  · intro h i hi
    exact mul_left_cancel₀ (ne_of_gt hi) ((h i (Finset.mem_univ _)).trans (mul_one _).symm)
  intro h i _
  rcases (hp i).eq_or_lt with he|he
  · rw [← he]; simp
  rw [h i he,mul_one]

theorem evaluation {w : F.Duo} (hw : F.Law w) (f : Module.Dual ℝ E) (hf : Good F.u f) :
    f (F.output w) ≤ 1 ∧ (f (F.output w) = 1 ↔ F.OnFace f (supported w.1) (supported w.2)) := by
  obtain ⟨a,b⟩ := F.half f hf w.1 hw.1
  obtain ⟨c,d⟩ := F.half (-f) (fun i => by simpa using hf i) w.2 hw.2.1
  simp only [LinearMap.neg_apply,neg_eq_iff_eq_neg] at d c
  have e : F.cost w.1 + F.cost w.2 = 1 := (map_add F.cost _ _).symm.trans hw.2.2
  change f (F.M w.1 - F.M w.2) ≤ 1 ∧ (f (F.M w.1 - F.M w.2) = 1 ↔ _)
  rw [map_sub,OnFace,← b,← d]
  constructor
  · linarith
  constructor
  · intro h; constructor <;> linarith
  rintro ⟨_,_⟩; linarith
theorem Full.active {w : F.Duo} (h : F.Full w) : ∃ f, Good F.u f ∧ f (F.output w) = 1 := by
  obtain ⟨f,hf,he⟩ := h.1.2.2.2
  exact ⟨f,hf,(F.evaluation (h.law F) f hf).2.mpr he⟩
theorem Full.nonzero {w : F.Duo} (h : F.Full w) : F.output w ≠ 0 := by
  obtain ⟨f,_,he⟩ := h.active F
  intro e; simp [e] at he
theorem solve {x : E} (hx : x ∈ convexHull ℝ (range (signed F.u)))
    {f : Module.Dual ℝ E} (hf : Good F.u f) (he : f x = 1) : ∃ w, F.Full w ∧ F.output w = x := by
  obtain ⟨w,hw,rfl,hl⟩ := F.optimal hx
  exact ⟨w,⟨⟨hw.1,hw.2.1,hl,f,hf,(F.evaluation hw f hf).2.mp he⟩,hw.2.2⟩,rfl⟩

theorem singleton (i : F.V) : F.Valid {i} ∅ := by
  obtain ⟨f,hf,he,hu⟩ := F.expose i
  obtain ⟨w,hw,eq⟩ := F.solve (subset_convexHull _ _ ⟨.inl i,rfl⟩) hf he
  obtain ⟨a,b⟩ := (F.evaluation (hw.law F) f hf).2.mp (by rw [eq]; exact he)
  apply hw.1.2.2.sub F _ (empty_subset _)
  rw [singleton_subset_iff]
  by_contra h
  have h₁ : w.1 = 0 := by
    ext j
    refine le_antisymm (le_of_not_gt (fun hj => ?_)) (hw.1.1 j)
    exact h ((Sum.inl.inj (hu (.inl j) (a j hj))) ▸ hj)
  have h₂ : w.2 = 0 := by
    ext j
    refine le_antisymm (le_of_not_gt (fun hj => ?_)) (hw.1.2.1 j)
    exact Sum.inr_ne_inl (hu (.inr j) (by simp [signed,b j hj]))
  have hh := hw.2
  change F.cost (w.1+w.2) = 1 at hh
  simp [h₁,h₂] at hh
end TopologicalFLM.Radial.Frame
