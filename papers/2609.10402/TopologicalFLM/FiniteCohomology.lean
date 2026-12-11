module

public import TopologicalFLM.FieldQuotientBasis

@[expose] public section
namespace TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
open TopComb
open TapeMachine.Bound

variable {F : Type} [Field F] [DecidableEq F]
variable {E : Type} [Wire E] {n : E → ℕ} {b s : E → Columns F} {z : E → List F}

section Cost
variable [Fintype F] [Wire F]
theorem select_poly (faith : Faithful F) (hn : Poly n) (hb : Poly b) (hs : Poly s) :
    Poly (fun e => select (n e) (b e) (s e)) := by
  obtain ⟨pn,hpn⟩ := bounded hn
  obtain ⟨ps,hps⟩ := bounded hs
  obtain ⟨m,hm⟩ := size_cap (A := F)
  have step : Poly (fun t : (E × Columns F) × List F => push (n t.1.1) (b t.1.1) t.1.2 t.2) := by
    have d : Poly (fun t : (E × Columns F) × List F => n t.1.1) := hn.comp left.fst
    have bs : Poly (fun t : (E × Columns F) × List F => b t.1.1 ++ t.1.2) := append.comp ((hb.comp left.fst).pair left.snd)
    exact (member_poly faith d bs right).cond left.snd
      ((poly_enum d ((entry_poly 0).comp (left.snd.pair right))).cons left.snd)
  apply fold_env [] (f := fun e => push (n e) (b e)) step hs (fixed []) (ps*(2*(pn*(2*const m+1))+1))
  intro e i _
  obtain ⟨hr,hl⟩ := select_shape_from (n e) (b e) ((s e).take i) [] (by simp [Rect])
  have hlen : (((s e).take i).foldl (push (n e) (b e)) []).length ≤ ps (size e) :=
    (by simpa using hl : _ ≤ ((s e).take i).length).trans
      ((by simp : ((s e).take i).length ≤ (s e).length).trans ((length_le _).trans (hps e)))
  have hd : n e ≤ pn (size e) := by simpa using hpn e
  exact (rect_bound m hm _ _ hr).trans (by change _ ≤ ps (size e)*(2*(pn (size e)*(2*m+1))+1);gcongr)
end Cost

/-- Representatives of cycles modulo the listed boundaries. -/
def reps (d : ℕ) (boundaries outgoing : Columns F) := select d boundaries (kernel d outgoing)

/-- The vector space of cochains satisfying all listed coboundary equations. -/
def cycles (d : ℕ) (rows : Columns F) : Submodule F (Vec F d) :=
  ⨅ i : Fin rows.length, LinearMap.ker (form (rows.get i))

omit [DecidableEq F] in
theorem mem_cycles (d : ℕ) (rows : Columns F) (x : Vec F d) :
    x ∈ cycles d rows ↔ ∀ r ∈ rows, form r x = 0 := by
  rw [cycles,Submodule.mem_iInf]
  exact ⟨fun h r hr => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr;exact h i,
    fun h i => h _ (List.get_mem ..)⟩

theorem kernel_space (d : ℕ) (rows : Columns F) : space d (kernel d rows) = cycles d rows := by
  ext x;rw [kernel_spec,mem_cycles]

/-- This realizes the usual cycles-modulo-boundaries space inside the ambient quotient. -/
noncomputable def quotientCyclesEquiv {d : ℕ} (B Z : Submodule F (Vec F d)) :
    (Z ⧸ B.comap Z.subtype) ≃ₗ[F] Z.map B.mkQ := by
  let f := B.mkQ.comp Z.subtype
  have hker : f.ker = B.comap Z.subtype := by ext x;simp [f]
  have hran : f.range = Z.map B.mkQ := by simp [f,LinearMap.range_comp]
  rw [← hker,← hran]
  exact f.quotKerEquivRange

theorem reps_basis (d : ℕ) (b rows : Columns F) :
    qspan d b (reps d b rows) = (cycles d rows).map (space d b).mkQ ∧
    LinearIndependent F (qcol d b (reps d b rows)) := by
  obtain ⟨h,i⟩ := select_spec d b (kernel d rows)
  exact ⟨h.trans (congrArg (Submodule.map (space d b).mkQ) (kernel_space d rows)),i⟩

theorem select_subspace (d : ℕ) (b s : Columns F) : space d (select d b s) ≤ space d s := by
  let Z := space d s
  have H (l a : Columns F) (hl : ∀ v ∈ l, read d v ∈ Z) (ha : space d a ≤ Z) :
      space d (l.foldl (push d b) a) ≤ Z := by
    induction l generalizing a with
    | nil => exact ha
    | cons v vs ih =>
      apply ih _ (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      unfold push;split_ifs
      · exact ha
      rw [space_cons,read_pad]
      exact sup_le (Submodule.span_le.mpr (by simpa using hl v List.mem_cons_self)) ha
  exact H s [] (fun _ hv => in_space_of_mem _ hv) (by rw [space_nil];exact bot_le)

theorem reps_cycles (d : ℕ) (b rows : Columns F) :
    space d (reps d b rows) ≤ cycles d rows :=
  (select_subspace d b (kernel d rows)).trans (kernel_space d rows).le

theorem reps_count (d : ℕ) (b rows : Columns F) :
    (reps d b rows).length = Module.finrank F ((cycles d rows).map (space d b).mkQ) := by
  obtain ⟨h,hi⟩ := reps_basis d b rows
  rw [← h,qspan_range,finrank_span_eq_card hi,Fintype.card_fin]

/-- Coefficients in a family of classes. Boundary coefficients are discarded. -/
def qcoords (d : ℕ) (b s : Columns F) (z : List F) :=
  (coords d (s++b) z).take s.length

omit [DecidableEq F] in
theorem combine_append (d : ℕ) (s b : Columns F) (c : List F) :
    combine d (s++b) (read _ c) = combine d s (read _ (c.take s.length)) +
      combine d b (read _ (c.drop s.length)) := by
  funext k
  simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,column]
  have trans (g : ℕ → F) : (∑ i : Fin (s++b).length, g i.val) = ∑ i : Fin (s.length+b.length), g i.val :=
    Fintype.sum_equiv (finCongr List.length_append) _ _ (fun _ => rfl)
  change (∑ i : Fin (s++b).length, entry 0 c i.val * entry 0 ((s++b).get i) k.val) = _
  let g := fun i : ℕ => entry 0 c i * entry 0 ((s++b)[i]?.getD []) k.val
  have he (i : Fin (s++b).length) : entry 0 c i.val * entry 0 ((s++b).get i) k.val = g i := by simp only [g,List.getElem?_eq_getElem i.isLt,Option.getD_some,List.get_eq_getElem]
  rw [Finset.sum_congr rfl (fun i _ => he i),trans g,Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl;intro i _
    simp [g,read,entry,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_append,i.isLt]
  apply Finset.sum_congr rfl;intro i _
  simp [g,read,entry,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_append,i.isLt]

theorem qcoords_correct (d : ℕ) (b s : Columns F) (z : List F)
    (h : (space d b).mkQ (read d z) ∈ qspan d b s) :
    (space d b).mkQ (combine d s (read _ (qcoords d b s z))) = (space d b).mkQ (read d z) := by
  have hm := (quotient_member ..).mp h
  rw [space_append,sup_comm,← space_append] at hm
  have he := coords_correct d (s++b) z ((member_iff ..).mpr hm)
  rw [combine_append] at he
  have hb : combine d b (read _ ((coords d (s++b) z).drop s.length)) ∈ space d b :=
    (mem_space ..).mpr ⟨_,rfl⟩
  have hz := (Submodule.Quotient.mk_eq_zero _).mpr hb
  change (space d b).mkQ _ = 0 at hz
  exact (by simpa only [map_add,hz,add_zero,qcoords] using congrArg (space d b).mkQ he)

theorem reps_poly [Fintype F] [Wire F] (faith : Faithful F) (hn : Poly n) (hb : Poly b) (hs : Poly s) :
    Poly (fun e => reps (n e) (b e) (s e)) :=
  select_poly faith hn hb ((kernel_poly faith).comp (hn.pair hs))

end TopologicalFLM.Algorithms.TapeMachine.FieldMatrix
