module

public import TopComb.Rips.Critical.ProjectivePacking
public import TopComb.Index.Connectivity
public import TopComb.Rips.CircleSample

/-! # Equally spaced lines in the projective circle and Theorem 5.1 of arXiv:2301.00246 -/

@[expose] public section

noncomputable section
namespace TopComb.Rips

open TopComb TopComb.Examples Real
open TopComb.Rips (circlePoint angle_circlePoint)

/-- `k+1` equally spaced unoriented lines with projective separation `π/(k+1)`. -/
theorem exists_packed_circle (k : ℕ) : ∃ C : Finset (RP 1),
    Rips.Packed (π / ((k:ℝ)+1)) C ∧ C.card = k+1 := by
  classical
  let δ := π / ((k:ℝ)+1)
  have hδ : 0 < δ := div_pos pi_pos (by positivity)
  have turns : ((k:ℝ)+1) * δ = π := by dsimp [δ]; field_simp
  let v (i : Fin (k+1)) := projection 1 (circlePoint ((i.val : ℝ)*δ))
  have ordered {i j : Fin (k+1)} (hij : i < j) : δ ≤ Rips.pdist (v i) (v j) := by
    have hgap : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hlast : (j.val:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show j.val ≤ k by omega)
    have hfirst : 0 ≤ (i.val:ℝ) := by positivity
    have lower : δ ≤ (j.val:ℝ)*δ - (i.val:ℝ)*δ := by nlinarith [mul_le_mul_of_nonneg_right hgap hδ.le]
    have upper : (j.val:ℝ)*δ - (i.val:ℝ)*δ ≤ π - δ := by
      nlinarith [mul_le_mul_of_nonneg_right hlast hδ.le,mul_nonneg hfirst hδ.le]
    rw [Rips.pdist_proj,Rips.sep,Rips.neg_right,angle_circlePoint (by linarith) (by linarith)]
    exact le_min lower (by linarith)
  have gap {i j : Fin (k+1)} (hij : i ≠ j) : δ ≤ Rips.pdist (v i) (v j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered h
    · have hh := ordered h
      dsimp only [v] at hh ⊢
      simp only [Rips.pdist_proj,Rips.sep,Rips.neg_right] at hh ⊢
      rw [Rips.comm (circlePoint ((i.val:ℝ)*δ))]
      exact hh
  have inj : Function.Injective v := by
    intro i j he
    by_contra h
    have hx := gap h
    rw [he] at hx
    exact hδ.not_ge (hx.trans (Rips.pdist_self _))
  refine ⟨Finset.univ.image v,?_,by simp [Finset.card_image_of_injective _ inj]⟩
  intro x hx y hy hxy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  exact gap (fun he => hxy (congrArg v he))

/-- The projective circle packing gives the critical bound in every degree. -/
theorem cnk_circle_le_of_packing (k : ℕ) : cnk 1 k ≤ π - π / ((k:ℝ)+1) := by
  obtain ⟨C,hC,size⟩ := exists_packed_circle k
  apply cnk_le_of_packed (by positivity) _ C hC size.ge
  exact (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by nlinarith [show 0 ≤ π*(k:ℝ) by positivity])

/-- Even-degree upper bound of Theorem 5.1 of arXiv:2301.00246, including degree zero. -/
theorem cnk_circle_even_le (l : ℕ) : cnk 1 (2*l) ≤ 2*π*l/(2*(l:ℝ)+1) := by
  convert cnk_circle_le_of_packing (2*l) using 1
  push_cast
  field_simp
  ring

/-- For `N = 2(2l+1)K` with `K ≥ l + 2` and `j = 2lK + 1`, the Vietoris–Rips complex at scale
`2πj/N` of `N` evenly spaced points of the circle is `2l`-connected (Theorem 8.2 of
arXiv:1410.4336, `Rips.connectedBelow_vr_circleSample`), so it has coindex `2l+1`; the sample sits
in the circle equivariantly and isometrically. -/
private theorem cnk_circle_odd_le_sample (l K : ℕ) (hK : l + 2 ≤ K) :
    cnk 1 (2*l+1) ≤ 2*π*l/(2*(l:ℝ)+1) + π/((2*(l:ℝ)+1)*K) := by
  classical
  have hN : Even (2*(2*l+1)*K) := ⟨(2*l+1)*K, by ring⟩
  have hN0 : 2*(2*l+1)*K ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have : NeZero (2*(2*l+1)*K) := ⟨hN0⟩
  have hKr : (l:ℝ) + 2 ≤ K := by exact_mod_cast hK
  have hNr : ((2*(2*l+1)*K : ℕ) : ℝ) = 2*(2*(l:ℝ)+1)*K := by push_cast; ring
  have hjr : ((2*l*K+1 : ℕ) : ℝ) = 2*(l:ℝ)*K+1 := by push_cast; ring
  have hKpos : (0:ℝ) < K := by linarith
  have hD : (0:ℝ) < 2*(2*(l:ℝ)+1)*K := by positivity
  have h0 : 0 ≤ 2*π*((2*l*K+1 : ℕ) : ℝ)/((2*(2*l+1)*K : ℕ) : ℝ) := by positivity
  have hr : 2*π*((2*l*K+1 : ℕ) : ℝ)/((2*(2*l+1)*K : ℕ) : ℝ) < π := by
    rw [hNr, hjr, div_lt_iff₀ hD]
    nlinarith [pi_pos]
  have h₂ : 2*π*((2*l*K+1 : ℕ) : ℝ)/((2*(2*l+1)*K : ℕ) : ℝ) <
      2*π*(((2*l*K+1 : ℕ) : ℝ)+1)/((2*(2*l+1)*K : ℕ) : ℝ) := by
    gcongr
    linarith
  have hc := Rips.connectedBelow_vr_circleSample hN l (j := 2*l*K+1) (by nlinarith)
    (by nlinarith) hr h0 le_rfl h₂
  let M := Rips.sample (Rips.circleSample (2*(2*l+1)*K)) (Rips.neg_mem_circleSample hN)
  have inv : Function.Involutive (Rips.action M hr h0) := by
    intro p
    apply Subtype.ext
    simp only [Rips.action,FlagComplex.action,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
    change Finsupp.mapDomain (M.s ∘ M.s) _ = _
    rw [show M.s ∘ M.s = id from funext M.ss, Finsupp.mapDomain_id]
  have hle : cnk 1 (2*l+1) ≤ 2*π*((2*l*K+1 : ℕ) : ℝ)/((2*(2*l+1)*K : ℕ) : ℝ) :=
    (criticalScale_mono_model M (Rips.whole 1) Subtype.val (fun _ => rfl) (fun _ _ => le_rfl)
      _).trans (criticalScale_le_of_coindex h0 hr (ConnectedCover.coindex inv hc))
  refine hle.trans (le_of_eq ?_)
  rw [hNr, hjr]
  field_simp

/-- Odd-degree upper bound of Theorem 5.1 of arXiv:2301.00246 from the connectivity of the
Vietoris–Rips complexes of
finite evenly spaced samples of the circle (Theorem 8.2 of arXiv:1410.4336, in the library), with
the sample size tending to infinity. -/
theorem cnk_circle_odd_le_circleSample (l : ℕ) : cnk 1 (2*l+1) ≤ 2*π*l/(2*(l:ℝ)+1) := by
  by_contra! hg
  set a := 2*π*l/(2*(l:ℝ)+1)
  have hd : 0 < cnk 1 (2*l+1) - a := by linarith
  have hl : (0:ℝ) < 2*(l:ℝ)+1 := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (max ((l:ℝ)+2) (π/((2*(l:ℝ)+1)*(cnk 1 (2*l+1) - a))))
  have hK₁ : (l:ℝ)+2 < K := (le_max_left _ _).trans_lt hK
  have hK₂ := (le_max_right _ _).trans_lt hK
  have hKpos : (0:ℝ) < K := by linarith
  rw [div_lt_iff₀ (by positivity)] at hK₂
  have hb := cnk_circle_odd_le_sample l K (by exact_mod_cast hK₁.le)
  have hsmall : π/((2*(l:ℝ)+1)*K) < cnk 1 (2*l+1) - a := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

end TopComb.Rips
