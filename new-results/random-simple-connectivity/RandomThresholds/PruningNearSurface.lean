import RandomThresholds.PruningSparseCharts

/-! Exact density lower bounds for each rational-H2-free pure active
normalized component. If there are few genuine free edges, the
component has near-critical edge density (flag) or triangle density
(LM). No surface nonsingularity assumption is used. -/
namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F) {M : ℕ} (A : ActiveConfig X M)
variable (c : ActiveComponent X A)

theorem component_two_edges_le (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    2*componentEdges X A c≤3*(terminalFaceLabels X c).card+(componentFreeEdges X A c).card := by
  classical
  let P := componentSupport X A c
  let Z := componentSupportComplex X A c
  letI : Fintype P := Fintype.ofFinite _
  letI : Fintype (X.SupportEdge P) := Fintype.ofFinite _
  letI : Fintype (X.SupportVertex P) := Fintype.ofFinite _
  have hpositive (e : X.SupportEdge P) : 0<Z.degree e := by
    obtain ⟨f,i,hi⟩ := X.support_every_edge P e
    exact card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,i,hi⟩⟩
  have hlocal (e : X.SupportEdge P) : 2≤Z.degree e+(if e∈Z.freeEdges then 1 else 0) := by
    have hp := hpositive e
    by_cases h : Z.degree e=1
    · have hm : e∈Z.freeEdges := mem_filter.mpr ⟨mem_univ _,h⟩
      simp [hm,h]
    · omega
  have hsum := sum_le_sum (s:=univ) (fun e _=>hlocal e)
  rw [sum_add_distrib,Z.sum_degree] at hsum
  have hfree : (∑ e : X.SupportEdge P, if e∈Z.freeEdges then 1 else 0)=Z.freeEdges.card := by
    rw [← card_filter]
    congr 1
    ext e
    simp
  rw [hfree] at hsum
  simp only [sum_const_nat (fun _ _=>rfl),card_univ] at hsum
  have hh := componentSupport_counts X A c hc
  have hf := componentSupport_free_count X A c hc
  rw [← Nat.card_eq_fintype_card,hh.2.1,← Nat.card_eq_fintype_card,hh.2.2,hf] at hsum
  omega

theorem component_euler_le_one (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    (componentVertices X A c:ℤ) - componentEdges X A c + (terminalFaceLabels X c).card≤1 := by
  have hχ := componentSupport_chi_le_one X A c hc
  have hh := componentSupport_counts X A c hc
  unfold normalizedChi at hχ
  rwa [hh.1,hh.2.1,hh.2.2] at hχ

theorem component_flag_density_lower (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    3*componentVertices X A c ≤ componentEdges X A c+(componentFreeEdges X A c).card+3 := by
  have he := component_two_edges_le X A c hc
  have hχ := component_euler_le_one X A c hc
  omega

theorem component_lm_density_lower (hc : Nonempty ((ActiveY X A).normalize.ComponentF c)) :
    2*componentVertices X A c ≤ (terminalFaceLabels X c).card+(componentFreeEdges X A c).card+2 := by
  have he := component_two_edges_le X A c hc
  have hχ := component_euler_le_one X A c hc
  omega

/-- An active component which is neither a small closed freeze group
nor free rich is large on the normalized vertex scale, using only
the actual face sparsity bound. -/
theorem component_bad_large (hc : c∈activeComponents X A)
    (hsmall : c∉smallClosedComponents X A)
    (q0 R K : ℕ) (hR : q0≤R) (hM : K*q0≤M)
    (hface : (terminalFaceLabels X c).card≤K*componentVertices X A c)
    (hbad : ¬componentVertices X A c≤R*(componentFreeEdges X A c).card) :
    q0<componentVertices X A c := by
  classical
  by_contra! hn
  have hfree : componentFreeEdges X A c=∅ := by
    apply card_eq_zero.mp
    by_contra hz
    have hp : 1≤(componentFreeEdges X A c).card := by omega
    exact hbad (hn.trans (hR.trans (by simpa using Nat.mul_le_mul_left R hp)))
  have hfc : (terminalFaceLabels X c).card≤M :=
    hface.trans ((Nat.mul_le_mul_left _ hn).trans hM)
  exact hsmall (mem_filter.mpr ⟨hc,hfc,hfree⟩)

theorem component_nearSurface_of_bad (hc : c∈activeComponents X A)
    (hsmall : c∉smallClosedComponents X A)
    (q0 R K : ℕ) (hq0 : 0<q0) (hR : q0≤R) (hM : K*q0≤M)
    (hface : (terminalFaceLabels X c).card≤K*componentVertices X A c)
    (hbad : ¬componentVertices X A c≤R*(componentFreeEdges X A c).card)
    (ε : ℝ) (hε : 1/(R:ℝ)+3/(q0:ℝ)≤ε) :
    q0<componentVertices X A c ∧
      (3-ε)*(componentVertices X A c:ℝ)≤(componentEdges X A c:ℝ) ∧
      (2-ε)*(componentVertices X A c:ℝ)≤((terminalFaceLabels X c).card:ℝ) := by
  let q := componentVertices X A c
  let d := (componentFreeEdges X A c).card
  have hq := component_bad_large X A c hc hsmall q0 R K hR hM hface hbad
  have hRpos : (0:ℝ)<R := by exact_mod_cast (hq0.trans_le hR)
  have hq0pos : (0:ℝ)<q0 := by exact_mod_cast hq0
  have hq' : (q0:ℝ)≤q := by exact_mod_cast hq.le
  have hqpos : (0:ℝ)≤q := by positivity
  have hd : (d:ℝ)<(q:ℝ)/(R:ℝ) := (lt_div_iff₀ hRpos).mpr (by
    rw [mul_comm]
    exact_mod_cast Nat.lt_of_not_ge hbad)
  have h3 : (3:ℝ)≤(3/(q0:ℝ))*(q:ℝ) := by
    calc
      _ = (3/(q0:ℝ))*(q0:ℝ) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq' (by positivity)
  have hδ : (d:ℝ)+3≤ε*(q:ℝ) := by
    calc
      _ ≤ (q:ℝ)/(R:ℝ)+(3/(q0:ℝ))*(q:ℝ) := add_le_add hd.le h3
      _ = (1/(R:ℝ)+3/(q0:ℝ))*(q:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε hqpos
  have hnon := terminalFaceLabels_nonempty X A c ((activeComponents_mem X A c).mp hc).1
  have hflag : (3:ℝ)*q≤(componentEdges X A c:ℝ)+d+3 := by
    exact_mod_cast component_flag_density_lower X A c hnon
  have hlm : (2:ℝ)*q≤((terminalFaceLabels X c).card:ℝ)+d+2 := by
    exact_mod_cast component_lm_density_lower X A c hnon
  exact ⟨hq,by change (3-ε)*(q:ℝ)≤_; linarith,by change (2-ε)*(q:ℝ)≤_; linarith⟩

#print axioms component_nearSurface_of_bad
#print axioms component_flag_density_lower
#print axioms component_lm_density_lower
#print axioms component_bad_large
end
end RandomThresholds.Pruning
