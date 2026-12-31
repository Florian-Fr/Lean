import RandomThresholds.LocalGlobalSeparator

/-! A quantitative area-window reduction via small planar face regions.

The reduction uses the actual area and perimeter of a diagram, and permits a
region to have holes. A `RegionHull` certificate lists the smaller minimal
subdiagrams filling the holes, and a minimal diagram filling the outside
boundary. The *geometric* production of these certificates for arbitrary
planar van Kampen diagrams is NOT asserted in this module. In particular,
this is not an implementation of the unconditional Papasoglu theorem.

The arithmetic argument below avoids requiring short balanced disk chords
(a long narrow capped cylinder is an obstruction to such a splitter). -/

namespace RandomThresholds.LocalGlobal

variable {Diagram : Type*}

/-- Certifies the area and perimeter of one face region and its planar outer
hull, obtained by filling its holes. All hole diagrams must have strictly
smaller area than the original. The diagram type is intended to be the type
of area-minimal diagrams, so the hull is itself minimal. -/
structure RegionHull (area perimeter : Diagram → ℕ) (original : Diagram) where
  regionArea : ℕ
  regionPerimeter : ℕ
  holes : List Diagram
  hull : Diagram
  properHole : ∀ h ∈ holes, area h < area original
  holePerimeter : (holes.map perimeter).sum ≤ regionPerimeter
  hullArea : area hull = regionArea + (holes.map area).sum
  hullPerimeter : perimeter hull ≤ regionPerimeter

/-- Certificates for regions of area at most m; delta measures the separator
perimeter overhead per triangle. This is explicit data, not a disk or
isoperimetry theorem. -/
structure RegionDivision (area perimeter : Diagram → ℕ) (original : Diagram)
    (m : ℕ) (delta : ℝ) where
  regions : List (RegionHull area perimeter original)
  smallRegion : ∀ R ∈ regions, R.regionArea ≤ m
  areaPartition : (regions.map RegionHull.regionArea).sum = area original
  perimeterBudget : ((regions.map RegionHull.regionPerimeter).sum : ℝ) ≤
    perimeter original + delta * area original

/-- A finite sum preserves a common linear bound, with exact multiplicity. -/
theorem list_sum_linear_bound {A : Type*} (xs : List A) (f g : A → ℕ) (k : ℝ)
    (h : ∀ x ∈ xs, (f x:ℝ) ≤ k*g x) :
    ((xs.map f).sum : ℝ) ≤ k*((xs.map g).sum : ℝ) := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [mul_add]
    linarith

/-- If the holes already satisfy the (weaker) global linear inequality, then
one region of area at most m satisfies the stronger local inequality. The
outer hull has area in the required local window whenever the conclusion
is not automatic from the region's perimeter. -/
theorem region_bound (area perimeter : Diagram → ℕ) (original : Diagram)
    (R : RegionHull area perimeter original) (m : ℕ) (c K : ℝ)
    (hc : 0 < c) (hK : 0 ≤ K) (hsmall : R.regionArea ≤ m)
    (hholes : ∀ h ∈ R.holes, (area h : ℝ) ≤ K*perimeter h)
    (hlocal : ∀ d : Diagram, (area d : ℝ) ≤ m*(1+K/c) → (area d : ℝ) ≤ c*perimeter d) :
    (R.regionArea : ℝ) ≤ c*R.regionPerimeter := by
  by_contra! hbad
  have hP : (R.regionPerimeter : ℝ) ≤ m/c := by
    apply (le_div_iff₀ hc).2
    have hm : (R.regionArea : ℝ) ≤ m := by exact_mod_cast hsmall
    nlinarith
  have hh := list_sum_linear_bound R.holes area perimeter K hholes
  have hp : ((R.holes.map perimeter).sum : ℝ) ≤ R.regionPerimeter := by exact_mod_cast R.holePerimeter
  have hH : ((R.holes.map area).sum : ℝ) ≤ K*(m/c) :=
    hh.trans (mul_le_mul_of_nonneg_left (hp.trans hP) hK)
  have hR : (R.regionArea : ℝ) ≤ m := by exact_mod_cast hsmall
  have hHull : (area R.hull : ℝ) ≤ m*(1+K/c) := by
    rw [R.hullArea, Nat.cast_add, mul_add, mul_one]
    have hEq : K*((m:ℝ)/c) = m*(K/c) := by ring
    rw [hEq] at hH
    linarith
  have hL := hlocal R.hull hHull
  have hper : (perimeter R.hull : ℝ) ≤ R.regionPerimeter := by exact_mod_cast R.hullPerimeter
  have hA : (R.regionArea : ℝ) ≤ area R.hull := by
    rw [R.hullArea, Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact (not_lt_of_ge (hA.trans (hL.trans (mul_le_mul_of_nonneg_left hper hc.le)))) hbad

/-- Local-to-global given the explicit geometric region-division obligation.
The local inequality is only required up to area `m*(1+K/c)`. In contrast to
an assumed Papasoglu conclusion, the region-division input consists of actual
parts, smaller hole diagrams, and their area/perimeter identities. -/
theorem local_to_global_of_regionDivision (area perimeter : Diagram → ℕ)
    (m : ℕ) (c K delta : ℝ) (hc : 0 < c) (hK : 2*c ≤ K)
    (hdelta : c*delta ≤ 1/2)
    (hlocal : ∀ d : Diagram, (area d : ℝ) ≤ m*(1+K/c) → (area d : ℝ) ≤ c*perimeter d)
    (hdivide : ∀ d : Diagram, m < area d → Nonempty (RegionDivision area perimeter d m delta)) :
    ∀ d : Diagram, (area d : ℝ) ≤ K*perimeter d := by
  classical
  have hK₀ : 0 ≤ K := by linarith
  have hKc : c ≤ K := by linarith
  intro d
  by_contra! hbad
  let P : ℕ → Prop := fun n => ∃ e : Diagram, area e = n ∧ K*perimeter e < (area e : ℝ)
  have hP : ∃ n, P n := ⟨area d, d, rfl, hbad⟩
  obtain ⟨e, he, hebad⟩ := Nat.find_spec hP
  have hsmaller : ∀ u : Diagram, area u < area e → (area u : ℝ) ≤ K*perimeter u := by
    intro u hu
    by_contra! hubad
    have hh : P (area u) := ⟨u, rfl, hubad⟩
    have hlt : area u < Nat.find hP := by rwa [← he]
    exact (Nat.find_min hP hlt) hh
  have hKdiv : 0 ≤ K/c := div_nonneg hK₀ hc.le
  have hmval : (m:ℝ) ≤ m*(1+K/c) := by nlinarith [mul_nonneg (Nat.cast_nonneg m) hKdiv]
  have hlarge : m < area e := by
    by_contra! hsmall
    have hsmall' : (area e : ℝ) ≤ m := by exact_mod_cast hsmall
    have hl := hlocal e (hsmall'.trans hmval)
    exact (not_lt_of_ge (hl.trans (mul_le_mul_of_nonneg_right hKc (Nat.cast_nonneg _)))) hebad
  obtain ⟨division⟩ := hdivide e hlarge
  have hR : ∀ R ∈ division.regions, (R.regionArea : ℝ) ≤ c*R.regionPerimeter := by
    intro R hR
    exact region_bound area perimeter e R m c K hc hK₀ (division.smallRegion R hR)
      (fun u hu => hsmaller u (R.properHole u hu)) hlocal
  have hsum := list_sum_linear_bound division.regions
    RegionHull.regionArea RegionHull.regionPerimeter c hR
  rw [division.areaPartition] at hsum
  have hmain := hsum.trans (mul_le_mul_of_nonneg_left division.perimeterBudget hc.le)
  have haux := mul_le_mul_of_nonneg_right hdelta (Nat.cast_nonneg (area e) : (0:ℝ) ≤ area e)
  have hL : (area e : ℝ) ≤ 2*c*perimeter e := by nlinarith
  exact (not_lt_of_ge (hL.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)))) hebad

/-- The local estimate in the manuscript implies the subquadratic
area-window test at the precise constants used there. This is the numerical
step of Ollivier's criterion, not the Papasoglu geometric proof. -/
theorem area_window_exclusion (r c K F l : ℝ) (hr : 0 < r) (hc : 0 ≤ c)
    (hK : 200*c*r^2 < K) (hF : K^2/2 ≤ F)
    (hcoarse : F ≤ c*r^2*l) (hl : 0 ≤ l) : 20000*F < l^2 := by
  by_contra! hbad
  have hKpos : 0 < K := by nlinarith [sq_nonneg r, mul_nonneg hc (sq_nonneg r)]
  have hFpos : 0 < F := by nlinarith
  have hm : 0 ≤ c*r^2 := by positivity
  have hsq : F^2 ≤ (c*r^2*l)^2 := (sq_le_sq₀ hFpos.le (by positivity)).2 hcoarse
  have hm2 : (200*c*r^2)^2 < K^2 := by
    exact (sq_lt_sq₀ (by positivity) hKpos.le).2 hK
  have hmul := mul_le_mul_of_nonneg_left hbad (sq_nonneg (c*r^2))
  have hmul' := mul_lt_mul_of_pos_right hm2 hFpos
  have hmul'' := mul_le_mul_of_nonneg_right hF hFpos.le
  nlinarith

end RandomThresholds.LocalGlobal
