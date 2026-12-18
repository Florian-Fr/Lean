module

public import BeyondPrimePowers.Birch.FinitePacking
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option

@[expose] public section

/-!
# A triangle and three spare vertices

Each triangle vertex is adjacent to at most one spare vertex. The finite check uses the three
internal edge bits and the four possible neighbors of each triangle vertex, including no neighbor.
-/

namespace BeyondPrimePowers.Birch

/-- The three edge labels of a triangle, in cyclic order, and the optional spare neighbor of
each vertex. The spare vertices form an independent set. -/
structure TriangleConfig where
  edge : Fin 3 → ZMod 2
  hit : Fin 3 → Option (Fin 3)

def TriangleConfig.cross (C : TriangleConfig) (a s : Fin 3) : ZMod 2 :=
  if C.hit a = some s then 1 else 0

/-- If the (a)-th triangle vertex is exchanged with the (s)-th spare vertex, the two
resulting triangle parities are the two entries below. -/
def TriangleConfig.exchange (C : TriangleConfig) (a s : Fin 3) : ZMod 2 × ZMod 2 :=
  (C.edge (a + 1) + C.cross (a + 1) s + C.cross (a + 2) s,
    C.cross a (s + 1) + C.cross a (s + 2))

/-- The configuration whose link at a spare vertex is a five-cycle. -/
def TriangleConfig.forbidden (C : TriangleConfig) : Prop :=
  (∀ a, C.edge a = 1) ∧
    ∃ x y z : Fin 3, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      C.hit 0 = some x ∧ C.hit 1 = some y ∧ C.hit 2 = some z

/-- A choice of the omitted vertex and of the sole spare vertex that can have any neighbor. -/
def TriangleConfig.HasChoice (C : TriangleConfig) : Prop :=
  ∃ a r : Fin 3, C.edge (a + 1) = 1 ∧ C.hit a = none ∧
    (∀ i s, s ≠ r → C.cross i s = 0) ∧
    (C.edge a = 1 → ∀ i, C.hit i = none)

private instance forbiddenDecidable (C : TriangleConfig) : Decidable C.forbidden := by
  unfold TriangleConfig.forbidden
  infer_instance

private instance hasChoiceDecidable (C : TriangleConfig) : Decidable C.HasChoice := by
  unfold TriangleConfig.HasChoice
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem triangleConfig_check :
    ∀ (e₀ e₁ e₂ : ZMod 2) (r₀ r₁ r₂ : Option (Fin 3)),
      let C : TriangleConfig := ⟨![e₀, e₁, e₂], ![r₀, r₁, r₂]⟩
      e₀ + e₁ + e₂ = 1 →
      (∀ a s, C.exchange a s ≠ (1, 1)) →
      ¬C.forbidden → C.HasChoice := by
  decide +kernel

/-- The finite exchange condition and the link condition yield a choice of an edge. -/
theorem TriangleConfig.hasChoice (C : TriangleConfig) (hodd : C.edge 0 + C.edge 1 + C.edge 2 = 1)
    (hex : ∀ a s, C.exchange a s ≠ (1, 1)) (hcycle : ¬C.forbidden) : C.HasChoice := by
  have he : (![C.edge 0, C.edge 1, C.edge 2] : Fin 3 → ZMod 2) = C.edge := by
    funext i
    fin_cases i <;> rfl
  have hr : (![C.hit 0, C.hit 1, C.hit 2] : Fin 3 → Option (Fin 3)) = C.hit := by
    funext i
    fin_cases i <;> rfl
  have hC : (⟨![C.edge 0, C.edge 1, C.edge 2], ![C.hit 0, C.hit 1, C.hit 2]⟩ :
      TriangleConfig) = C := by
    rw [he, hr]
  have h := triangleConfig_check (C.edge 0) (C.edge 1) (C.edge 2)
    (C.hit 0) (C.hit 1) (C.hit 2) hodd
  rw [hC] at h
  exact h hex hcycle

variable {V : Type*} [DecidableEq V] (g : EdgeLabel V)

omit [DecidableEq V] in
/-- The six-vertex obstruction consists of a triangle matched to three independent vertices. -/
theorem EdgeLabel.no_matched_triangle (hlink : g.NoLinkFiveCycle) (a b c x y z : V)
    (hbc : g.label b c = 1)
    (hbx : g.label b x = 0)
    (hby : g.label b y = 1)
    (hbz : g.label b z = 0)
    (hcx : g.label c x = 0)
    (hcy : g.label c y = 0)
    (hcz : g.label c z = 1)
    (hxy : g.label x y = 0)
    (hxz : g.label x z = 0)
    (hyz : g.label y z = 0)
    (hab : g.label a b = 1)
    (hac : g.label a c = 1)
    (hax : g.label a x = 1)
    (hay : g.label a y = 0)
    (haz : g.label a z = 0) : False := by
  let v : Fin 5 → V := ![b, c, z, a, y]
  apply hlink x v
  · intro r
    fin_cases r
    · change g.triple x b c = 1
      rw [EdgeLabel.triple, ← g.symm b x, hbx, hbc, hcx]
      decide
    · change g.triple x c z = 1
      rw [EdgeLabel.triple, ← g.symm c x, hcx, hcz, ← g.symm x z, hxz]
      decide
    · change g.triple x z a = 1
      rw [EdgeLabel.triple, hxz, ← g.symm a z, haz, hax]
      decide
    · change g.triple x a y = 1
      rw [EdgeLabel.triple, ← g.symm a x, hax, hay, ← g.symm x y, hxy]
      decide
    · change g.triple x y b = 1
      rw [EdgeLabel.triple, hxy, ← g.symm b y, hby, hbx]
      decide
  · intro r
    fin_cases r
    · change g.triple x b z = 0
      rw [EdgeLabel.triple, ← g.symm b x, hbx, hbz, ← g.symm x z, hxz]
      decide
    · change g.triple x c a = 0
      rw [EdgeLabel.triple, ← g.symm c x, hcx, ← g.symm a c, hac, hax]
      decide
    · change g.triple x z y = 0
      rw [EdgeLabel.triple, hxz, ← g.symm y z, hyz, ← g.symm x y, hxy]
      decide
    · change g.triple x a b = 0
      rw [EdgeLabel.triple, ← g.symm a x, hax, hab, hbx]
      decide
    · change g.triple x y c = 0
      rw [EdgeLabel.triple, hxy, ← g.symm c y, hcy, hcx]
      decide

omit [DecidableEq V] in
/-- A packed triangle with three independent unused vertices admits a choice of an edge.
All cross edges use at most one spare vertex. The tip of the chosen edge has no spare neighbors. -/
theorem EdgeLabel.choose_triangle_edge (hlink : g.NoLinkFiveCycle) (t s : Fin 3 → V)
    (hodd : g.triple (t 0) (t 1) (t 2) = 1)
    (hspare : ∀ i j, g.label (s i) (s j) = 0)
    (hrow : ∀ i j k, g.Adj (t i) (s j) → g.Adj (t i) (s k) → j = k)
    (hex : ∀ i j, ¬(g.triple (t (i + 1)) (t (i + 2)) (s j) = 1 ∧
      g.triple (t i) (s (j + 1)) (s (j + 2)) = 1)) :
    ∃ i r : Fin 3, g.Adj (t (i + 1)) (t (i + 2)) ∧
      (∀ j, g.label (t i) (s j) = 0) ∧ (∀ a j, j ≠ r → g.label (t a) (s j) = 0) ∧
      (g.Adj (t i) (t (i + 1)) → ∀ a j, g.label (t a) (s j) = 0) := by
  classical
  let hit (i : Fin 3) : Option (Fin 3) :=
    if h : ∃ j, g.Adj (t i) (s j) then some h.choose else none
  let C : TriangleConfig := ⟨fun i => g.label (t i) (t (i+1)), hit⟩
  have hHit (i j) : (C.hit i = some j) ↔ g.Adj (t i) (s j) := by
    change hit i = some j ↔ _
    unfold hit
    split_ifs with h
    · exact ⟨fun he => (Option.some.inj he) ▸ h.choose_spec,
        fun hj => congrArg some (hrow i _ _ h.choose_spec hj)⟩
    · exact ⟨False.elim, fun hj => (h ⟨j, hj⟩).elim⟩
  have hCross (i j) : C.cross i j = g.label (t i) (s j) := by
    simp only [TriangleConfig.cross, hHit]
    split_ifs with h
    · exact h.symm
    · exact (bit_eq_zero_of_ne_one h).symm
  have hCycle : ¬C.forbidden := by
    rintro ⟨hE, x, y, z, hxy, hyz, hzx, hx, hy, hz⟩
    have ha (j : Fin 3) (h : j ≠ x) : g.label (t 0) (s j) = 0 :=
      bit_eq_zero_of_ne_one (fun hj => h (Option.some.inj (((hHit 0 j).mpr hj).symm.trans hx)))
    have hb (j : Fin 3) (h : j ≠ y) : g.label (t 1) (s j) = 0 :=
      bit_eq_zero_of_ne_one (fun hj => h (Option.some.inj (((hHit 1 j).mpr hj).symm.trans hy)))
    have hc (j : Fin 3) (h : j ≠ z) : g.label (t 2) (s j) = 0 :=
      bit_eq_zero_of_ne_one (fun hj => h (Option.some.inj (((hHit 2 j).mpr hj).symm.trans hz)))
    exact g.no_matched_triangle hlink (t 0) (t 1) (t 2) (s x) (s y) (s z)
      (hE 1) (hb x hxy) ((hHit 1 y).mp hy) (hb z hyz.symm)
      (hc x hzx.symm) (hc y hyz) ((hHit 2 z).mp hz)
      (hspare x y) (hspare x z) (hspare y z)
      (hE 0) ((g.symm _ _).trans (hE 2)) ((hHit 0 x).mp hx) (ha y hxy.symm) (ha z hzx)
  have hAdd (i : Fin 3) : i + 1 + 1 = i + 2 := add_assoc i 1 1
  have hEx (i j) : C.exchange i j ≠ (1, 1) := by
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change C.edge (i + 1) + C.cross (i + 1) j + C.cross (i + 2) j = 1 at h₁
    change C.cross i (j + 1) + C.cross i (j + 2) = 1 at h₂
    rw [hCross, hCross] at h₁ h₂
    change g.label (t (i+1)) (t (i+1+1)) + _ + _ = _ at h₁
    exact hex i j ⟨by
      unfold EdgeLabel.triple
      rw [g.symm (s j) (t (i + 1))]
      rw [hAdd] at h₁
      simpa only [add_assoc, add_comm, add_left_comm] using h₁, by
      unfold EdgeLabel.triple
      rw [hspare, add_zero, g.symm (s (j+2)) (t i)]
      exact h₂⟩
  have hOdd : C.edge 0 + C.edge 1 + C.edge 2 = 1 := hodd
  obtain ⟨i, r, hEdge, hNone, hS, hAll⟩ := C.hasChoice hOdd hEx hCycle
  refine ⟨i, r, ?_, ?_, ?_, ?_⟩
  · change g.label (t (i+1)) (t (i+2)) = 1
    simpa only [C, hAdd] using hEdge
  · intro j
    exact bit_eq_zero_of_ne_one (fun h => by
      have := (hHit i j).mpr h
      rw [hNone] at this
      contradiction)
  · intro a j h
    exact (hCross a j).symm.trans (hS a j h)
  · intro h a j
    exact bit_eq_zero_of_ne_one (fun h' => by
      have hh := (hHit a j).mpr h'
      rw [hAll h a] at hh
      contradiction)

end BeyondPrimePowers.Birch
