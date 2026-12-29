module

public import TopComb.CapCovering.Cover
import TopComb.PolynomialPlanks.ZoneCorollaries

/-! # The dual covering theorem for zones, arXiv:2006.02192 -/

@[expose] public section
noncomputable section
namespace TopComb.CapCovering
open Finset Real InnerProductGeometry PolynomialPlanks
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type}

/-- The zone dual to a cap, with half-width the cap radius. -/
def zone (C : Cap E) : Set E :=
  {x | ‖x‖ = 1 ∧ ∃ y ∈ C.points, ⟪x,y⟫ = 0}

/-- The dual description agrees with the angular distance to the great sphere. -/
theorem zone_iff (hd : 2 ≤ Module.finrank ℝ E) (C : Cap E) {x : E} (hx : ‖x‖ = 1) :
    x ∈ zone C ↔ ∃ y, ‖y‖ = 1 ∧ ⟪C.center,y⟫ = 0 ∧ angle x y ≤ C.radius := by
  have hc : C.center ≠ 0 := norm_ne_zero_iff.mp (by rw [C.unit]; exact one_ne_zero)
  have hx' : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  rw [mem_zone_iff hd hc hx,angle_comm,← mem_zone_iff hd hx' C.unit]
  constructor
  · rintro ⟨_,y,⟨hy,ha⟩,ht⟩
    exact ⟨y,hy,ht,ha⟩
  · rintro ⟨y,hy,ht,ha⟩
    exact ⟨hx,y,⟨hy,ha⟩,ht⟩

/-- Complement of the union of the zones in the sphere. -/
def outside (F : ι → Cap E) := {x : E | ‖x‖ = 1 ∧ ∀ i, x ∉ zone (F i)}

private theorem normalized {F : ι → Cap E} {z : E} (hz : z ≠ 0)
    (h : ∀ i, ∀ y ∈ (F i).points, ⟪z,y⟫ ≠ 0) : ‖z‖⁻¹ • z ∈ outside F := by
  refine ⟨by simp [norm_smul,hz], ?_⟩
  rintro i ⟨_,y,hy,he⟩
  rw [real_inner_smul_left] at he
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hz)) (h i y hy) he

private theorem propagate {F : ι → Cap E} {x z : E} (hx : x ∈ outside F)
    (hz : z ∈ connectedComponentIn (outside F) x) {v : E}
    (hv : ∀ u ∈ outside F, ⟪u,v⟫ ≠ 0) (hp : 0 < ⟪x,v⟫) :
    0 < ⟪z,v⟫ := by
  by_contra! he
  have h : Continuous (fun w : E => ⟪w,v⟫) := continuous_id.inner continuous_const
  obtain ⟨w,hw,hh⟩ := isPreconnected_connectedComponentIn.intermediate_value hz
    (mem_connectedComponentIn hx) h.continuousOn (show (0:ℝ) ∈ Set.Icc ⟪z,v⟫ ⟪x,v⟫ from
      ⟨he,hp.le⟩)
  exact hv w (connectedComponentIn_subset _ _ hw) hh

variable [Fintype ι]

/-- **Theorem 5** of arXiv:2006.02192. The component condition says that
two points of the complement are in the same component up to antipodes. -/
theorem zones (hd : 2 ≤ Module.finrank ℝ E) (F : ι → Cap E)
    (hs : ∑ i, (F i).radius < π/2)
    (h : ∀ x ∈ outside F, ∀ y ∈ outside F,
      y ∈ connectedComponentIn (outside F) x ∨ y ∈ connectedComponentIn (outside F) (-x)) :
    ∃ C : Cap E, C.radius = ∑ i, (F i).radius ∧ ∀ i, zone (F i) ⊆ zone C := by
  classical
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hex : ∃ x, x ∈ outside F := by
    by_contra! he
    apply hs.not_ge
    apply pi_div_two_le_sum_radius_of_forall_greatSphere hd (fun i => (F i).center)
      (fun i => (F i).radius)
      (fun i => norm_ne_zero_iff.mp (by rw [(F i).unit]; exact one_ne_zero))
      (fun i => (F i).nonneg)
    intro x hx
    by_contra! hn
    exact he _ (normalized hx (F := F) fun i y hy hxy => (hn i y hy.1 hxy).not_ge hy.2)
  obtain ⟨x,hx⟩ := hex
  have hx' : -x ∈ outside F := by
    refine ⟨by rw [norm_neg,hx.1],?_⟩
    rintro i ⟨_,y,hy,he⟩
    exact hx.2 i ⟨hx.1,y,hy,by simpa using he⟩
  have hu (i) : (F i).center ∈ (F i).points := by
    have hi : (F i).center ≠ 0 := norm_ne_zero_iff.mp (by rw [(F i).unit]; exact one_ne_zero)
    exact ⟨(F i).unit, by rw [angle_self hi]; exact (F i).nonneg⟩
  have sign (i) : ∃ b, 0 < ⟪x, flip b (F i).center⟫ := by
    have ht : ⟪x,(F i).center⟫ ≠ 0 := fun he => hx.2 i ⟨hx.1,_,hu i,he⟩
    rcases ht.lt_or_gt with ht|ht
    · exact ⟨true,by simp [ht]⟩
    · exact ⟨false,ht⟩
  choose b hb using sign
  let G (i) : Cap E := ⟨flip (b i) (F i).center,by simp [(F i).unit],
    (F i).radius,(F i).nonneg⟩
  have hin (i y) (hy : y ∈ (F i).points) : flip (b i) y ∈ (G i).points :=
    ⟨by rw [norm_flip,hy.1], by simpa [G,angle_flip] using hy.2⟩
  have hn : Nonseparable univ G := by
    intro v d hd' i _ j _
    have hp (k) := hd' k (mem_univ _) _ (hin k _ (hu k))
    have hv : v ≠ 0 := by intro he; simpa [he] using hp i
    have hfree := normalized (F := F) hv fun k y hy he => by
      have hp' := hd' k (mem_univ _) _ (hin k _ hy)
      rw [flip_flip] at hp'
      cases hd : (d k ^^ b k) <;> simp [hd,he] at hp'
    have key (k) (u) (hu' : u ∈ outside F) : ⟪u,flip (b k) (F k).center⟫ ≠ 0 := by
      have ht : ⟪u,(F k).center⟫ ≠ 0 := fun he => hu'.2 k ⟨hu'.1,_,hu k,he⟩
      cases b k <;> simp [ht]
    let z := ‖v‖⁻¹ • v
    have hdv (k) : 0 < ⟪z,flip (d k) (flip (b k) (F k).center)⟫ := by
      rw [show z = ‖v‖⁻¹ • v from rfl,real_inner_smul_left]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) (hp k)
    rcases h x hx z hfree with h₁|h₂
    · have hd₀ (k) : d k = false := by
        have ht := propagate hx h₁ (key k) (hb k)
        cases he : d k
        · rfl
        · have hneg := hdv k
          rw [he,flip_true,inner_neg_right] at hneg
          linarith
      rw [hd₀,hd₀]
    · have hd₁ (k) : d k = true := by
        have ht := propagate hx' h₂ (v := -flip (b k) (F k).center)
          (by intro u hu'; simpa using key k u hu') (by simpa using hb k)
        rw [inner_neg_right] at ht
        cases he : d k
        · have hpos := hdv k
          rw [he,flip_false] at hpos
          linarith
        · rfl
      rw [hd₁,hd₁]
  obtain ⟨v,hv,hc⟩ := cover hn hs
  refine ⟨⟨v,hv,_,sum_nonneg (fun i _ => (F i).nonneg)⟩,rfl,?_⟩
  rintro i y ⟨hy,u,hu',he⟩
  exact ⟨hy,_,hc i (mem_univ _) (hin i u hu'),by cases b i <;> simp [he]⟩

end TopComb.CapCovering
