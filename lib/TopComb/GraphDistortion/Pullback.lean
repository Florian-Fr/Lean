module

public import TopComb.GraphDistortion.Atlas

/-!
# Injectivity for small-distortion maps

Pullback is defined on short pairs, without a continuity assumption on the map.
A partial inverse on a tube and the edge decomposition give enough preimages to
apply finite counting.
-/

@[expose] public section
namespace TopComb.GraphDistortion
open Set Metric TauCeti GromovHyperbolic ENNReal

open Filter Topology

variable {X E : Type*} [MetricSpace X] {f : X → X} {A B : Charge X} {r δ : ℝ}

/-- Charge on pairs obtained by evaluating at their images. -/
def pull (f : X → X) (A : Charge X) : Charge X := fun x y => A (f x) (f y)

theorem Approx.near (hf : Approx f δ) (hδ : δ < 2*r) (x : X) :
    ∀ᶠ y in 𝓝 x, dist (f x) (f y) < 2*r ∧ dist x y < 2*r := by
  refine Metric.eventually_nhds_iff.mpr ⟨2*r-δ,by linarith,fun y hy => ?_⟩
  rw [dist_comm] at hy
  constructor <;> linarith [(abs_le.mp (hf x y)).1,(abs_nonneg _).trans (hf x y)]

theorem Approx.cocycle (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (h : Cocycle univ (8*r) A) : Cocycle univ (2*r) (pull f A) := by
  have bd {x y} (hd : dist x y < 2*r) : dist (f x) (f y) < 8*r := by
    linarith [(abs_le.mp (hf x y)).1]
  exact fun _ _ _ _ _ _ a b c => h _ trivial _ trivial _ trivial (bd a) (bd b) (bd c)

variable [IsGeodesicSpace X]

theorem Approx.respects (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (ha : Cocycle univ (8*r) A) (hb : Cocycle univ (8*r) B) (h : charges A = charges B) :
    charges (pull f A) = charges (pull f B) := by
  obtain ⟨b,hb'⟩ := charges_eq.mp h
  refine charges_eq.mpr ⟨b ∘ f,fun x _ => ?_⟩
  filter_upwards [hf.near hδ x] with y hy _
  exact ExactOn.segment (ha.sub hb) hb' (x := f x) (y := f y) (by linarith [hy.1])
    (fun _ _ => trivial)

theorem Approx.surjects (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (G : Core X E) [Fintype E] (hg : G.Spans) (hw : ∀ i, 8*r ≤ (G.w i).len/3)
    (ha : Cocycle univ (8*r) A) :
    ∃ v, charges (pull f (G.form v)) = charges A := by
  classical
  let U := tube (f '' univ) r
  have hu (x) : f x ∈ U := into_tube hr ⟨x,trivial,rfl⟩
  have ex (x) : ∃ z, x ∈ U → dist x (f z) < r := by
    by_cases hx : x ∈ U
    · obtain ⟨_,⟨z,_,rfl⟩,hd⟩ := hx
      exact ⟨z,fun _ => hd⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose g h using ex
  have bd {x y} (hx : x ∈ U) (hy : y ∈ U) (hd : dist x y < 2*r) :
      dist (g x) (g y) < 8*r := by
    linarith [(abs_le.mp (hf (g x) (g y))).2,h x hx,h y hy,dist_comm x (f (g x)),
      dist_triangle (f (g x)) x y,dist_triangle (f (g x)) y (f (g y))]
  have hh : Cocycle U (2*r) (pull g A) :=
    fun _ hx _ hy _ hz a b c => ha _ trivial _ trivial _ trivial
      (bd hx hy a) (bd hy hz b) (bd hx hz c)
  obtain ⟨v,b,hb⟩ := G.represent hg (by positivity) hh (fun i => by linarith [hw i])
  have eg (x) : dist x (g (f x)) < 3*r := by
    linarith [(abs_le.mp (hf x (g (f x)))).2,h (f x) (hu x)]
  refine ⟨v,Eq.symm (charges_eq.mpr
    ⟨fun x => A x (g (f x)) + b (f x),fun x _ => ?_⟩)⟩
  filter_upwards [hf.near hδ x] with y hy _
  have hz : ∀ z, dist (f x) z + dist z (f y) = dist (f x) (f y) → z ∈ U := by
    intro z he
    by_cases hd : dist z (f y) < r
    · exact ⟨_,⟨y,trivial,rfl⟩,hd⟩
    exact ⟨_,⟨x,trivial,rfl⟩,by rw [dist_comm]; linarith [hy.1]⟩
  have h₀ := ExactOn.segment (hh.sub (G.form_cocycle v (fun i => by linarith [hw i]))) hb hy.1 hz
  have he : dist x (g (f y)) < 8*r := by linarith [hy.2,eg y,dist_triangle x y (g (f y))]
  have h₁ := ha x trivial y trivial (g (f y)) trivial (by linarith [hy.2]) (by linarith [eg y]) he
  have h₂ := ha x trivial (g (f x)) trivial (g (f y)) trivial (by linarith [eg x])
    (bd (hu x) (hu y) hy.1) he
  simp only [pull,Pi.sub_apply] at h₀ ⊢
  rw [← h₂] at h₁
  rw [eq_sub_of_add_eq h₁,sub_eq_iff_eq_add.mp h₀]
  abel

theorem Approx.injects (hf : Approx f δ) (hδ : δ < 2*r) (hr : 0 < r)
    (G : Core X E) [Fintype E] (hg : G.Spans) (hw : ∀ i, 8*r ≤ (G.w i).len/3) :
    ∀ v w, charges (pull f (G.form v)) = charges (pull f (G.form w)) →
      charges (G.form v) = charges (G.form w) := by
  apply finite_reflection (R := fun v => charges (G.form v))
    (T := fun v => charges (pull f (G.form v))) (fun v w =>
      hf.respects hδ hr (G.form_cocycle v hw) (G.form_cocycle w hw))
  rintro _ ⟨v,rfl⟩
  exact hf.surjects hδ hr G hg hw (G.form_cocycle v hw)

end TopComb.GraphDistortion
