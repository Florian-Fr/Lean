import RandomThresholds.LocalGlobalCycleArc

/-! Exact parameter and coordinate descriptions of a proper marked
initial cyclic arc, including both endpoints. -/

namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex Set
noncomputable section

def initialArc (b k : ℕ) : Set (indexCycleComplex b).Realization :=
  {x | ∃ i : Fin (b+3), i.val<k ∧ x.val.support⊆indexEdge i}

theorem cycleParam_segment (b : ℕ) (i : Fin (b+3)) (r : ℝ) (hr0 : 0≤r) (hr1 : r≤1) :
    (cycleParam b ⟨i.val+r,⟨by positivity,by
      have h : (i.val:ℝ)+1≤(b+3:ℕ) := by exact_mod_cast i.isLt
      linarith⟩⟩).val =
      (1-r) • Finsupp.single i 1 + r • Finsupp.single (i+1) 1 := by
  let t : CycleTime b := ⟨i.val+r,⟨add_nonneg (Nat.cast_nonneg _) hr0,by
    have h : (i.val:ℝ)+1≤(b+3:ℕ) := by exact_mod_cast i.isLt
    linarith⟩⟩
  have h := cycleParam_coord b t
  change cycleCoord b (cycleParam b t)=Planar.polygonPath (cycleVertex b) (i.val+r) at h
  rw [Planar.polygonPath_add i.isLt hr0 hr1,Fin.cast_val_eq_self] at h
  ext j
  have hj := congrFun h j
  change (cycleParam b t).val j = _ at hj
  change (cycleParam b t).val j = _
  rw [hj,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply]
  simp [cycleVertex,coordVertex,Finsupp.single_apply,eq_comm]

theorem cycleParam_segment_support (b : ℕ) (i : Fin (b+3)) (r : ℝ) (hr0 : 0≤r) (hr1 : r≤1) :
    (cycleParam b ⟨i.val+r,⟨by positivity,by
      have h : (i.val:ℝ)+1≤(b+3:ℕ) := by exact_mod_cast i.isLt
      linarith⟩⟩).val.support⊆indexEdge i := by
  rw [cycleParam_segment b i r hr0 hr1]
  intro j hj
  by_contra hn
  have h₁ : j≠i := fun h => hn (h ▸ by simp [indexEdge])
  have h₂ : j≠i+1 := fun h => hn (h ▸ by simp [indexEdge])
  exact Finsupp.mem_support_iff.mp hj (by simp [h₁,h₂])

theorem cycleParam_exists_segment (b : ℕ) (x : (indexCycleComplex b).Realization) (i : Fin (b+3))
    (h : x.val.support⊆indexEdge i) :
    ∃ r : ℝ, 0≤r ∧ r≤1 ∧ ∃ t : CycleTime b, t.val=i.val+r ∧ cycleParam b t=x := by
  have hs := (coord_segment_iff (indexCycleComplex b) x (index_ne_next i)).mpr h
  rw [segment_eq_image] at hs
  obtain ⟨r,hr,he⟩ := hs
  let t : CycleTime b := ⟨i.val+r,⟨add_nonneg (Nat.cast_nonneg _) hr.1,by
    have h : (i.val:ℝ)+1 ≤ (b+3:ℕ) := by exact_mod_cast i.isLt
    linarith [hr.2]⟩⟩
  refine ⟨r,hr.1,hr.2,t,rfl,(cycleCoord_embedding b).injective ?_⟩
  rw [cycleParam_coord]
  change Planar.polygonPath (cycleVertex b) (i.val+r)=cycleCoord b x
  rw [Planar.polygonPath_add i.isLt hr.1 hr.2,Fin.cast_val_eq_self]
  exact he

theorem cycleParam_initialArc (b k : ℕ) (hk : 0<k) (hk' : k<b+3) (t : CycleTime b) :
    cycleParam b t∈initialArc b k ↔ t.val≤k ∨ t.val=(b+3:ℕ) := by
  have hkn : (k:ℝ)<(b+3:ℕ) := by exact_mod_cast hk'
  constructor
  · rintro ⟨i,hi,hs⟩
    obtain ⟨r,hr₀,hr₁,s,hs',he⟩ := cycleParam_exists_segment b (cycleParam b t) i hs
    have his : (i.val:ℝ)+1≤k := by exact_mod_cast hi
    have hsk : s.val≤k := by linarith
    rcases (cycleParam_fibers b s t).mp he with h|h|h
    · exact Or.inl (h ▸ hsk)
    · exact Or.inr h.2
    · exact False.elim (by linarith [h.2])
  · rintro (ht|ht)
    · rcases eq_or_lt_of_le ht with ht'|hlt
      · let i : Fin (b+3) := ⟨k-1,by omega⟩
        have hi : i.val<k := by dsimp [i]; omega
        have hval : (i.val:ℝ)+1=k := by
          change ((k-1:ℕ):ℝ)+1=k
          rw [Nat.cast_sub (by omega),Nat.cast_one]
          ring
        let s : CycleTime b := ⟨i.val+1,⟨by positivity,by rw [hval]; exact hkn.le⟩⟩
        have he : t=s := Subtype.ext (ht'.trans hval.symm)
        rw [he]
        exact ⟨i,hi,cycleParam_segment_support b i 1 zero_le_one le_rfl⟩
      · obtain ⟨i,hi,r,hr₀,hr₁,hr⟩ := Planar.exists_floor_decomp (show t.val∈Ico (0:ℝ) (b+3:ℕ) from
          ⟨t.property.1,hlt.trans hkn⟩)
        have hik : i<k := by
          by_contra! h
          have h' : (k:ℝ) ≤ (i:ℝ) := by exact_mod_cast h
          linarith
        let j : Fin (b+3) := ⟨i,hi⟩
        let s : CycleTime b := ⟨i+r,⟨by positivity,by
          have h' : (i:ℝ)+1≤(b+3:ℕ) := by exact_mod_cast hi
          linarith⟩⟩
        have he : t=s := Subtype.ext hr
        rw [he]
        exact ⟨j,hik,cycleParam_segment_support b j r hr₀ hr₁.le⟩
    · let s : CycleTime b := ⟨0,⟨le_rfl,by positivity⟩⟩
      have he : cycleParam b t=cycleParam b s := (cycleParam_fibers b t s).mpr
        (Or.inr (Or.inr ⟨rfl,ht⟩))
      rw [he]
      refine ⟨0,hk,?_⟩
      have hseg := cycleParam_segment_support b 0 0 le_rfl zero_le_one
      exact (show (⟨((0:Fin (b+3)).val:ℝ)+0,by constructor <;> simp; positivity⟩ : CycleTime b)=s from Subtype.ext (by simp [s])) ▸ hseg

theorem arcTime_mid (b k : ℕ) (hk : 0<k) : arcTime b k k=1 := by
  rw [arcTime,ite_eq_left le_rfl,div_self (by exact_mod_cast hk.ne')]

/-- The marked cycle homeomorphism takes exactly the initial arc
of k edges to the first edge of the triangular cycle. -/
theorem arcCycleHomeo_initialArc (b k : ℕ) (hk : 0<k) (hk' : k<b+3)
    (x : (indexCycleComplex b).Realization) :
    x∈initialArc b k ↔ arcCycleHomeo b k hk hk' x∈initialArc 0 1 := by
  obtain ⟨t,rfl⟩ := surjective_cycleParam b x
  rw [arcCycleHomeo_param,cycleParam_initialArc b k hk hk',cycleParam_initialArc 0 1 (by decide) (by decide)]
  change (t.val≤k ∨ t.val=(b+3:ℕ)) ↔ arcTime b k t.val≤1 ∨ arcTime b k t.val=3
  have hmono := arcTime_strictMono b k hk hk'
  have hle : arcTime b k t.val≤1 ↔ t.val≤k := by
    exact ⟨fun h => hmono.le_iff_le.mp (h.trans_eq (arcTime_mid b k hk).symm),
      fun h => (hmono.monotone h).trans_eq (arcTime_mid b k hk)⟩
  have he : arcTime b k t.val=3 ↔ t.val=(b+3:ℕ) :=
    ⟨fun h => hmono.injective (h.trans (arcTime_end b k hk').symm),
      fun h => by rw [h]; exact arcTime_end b k hk'⟩
  rw [hle,he]

end
end RandomThresholds.LocalGlobal
