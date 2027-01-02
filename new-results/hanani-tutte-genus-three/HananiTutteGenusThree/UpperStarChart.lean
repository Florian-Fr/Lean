import HananiTutteGenusThree.UpperArcs

/-!
# A chart at a vertex of degree four of a ribbon surface

Let `x₀` be a vertex of degree four of a ribbon graph, with darts `d₀,d₁,d₂,d₃` in rotation
order. In the ribbon triangulation the closed star of the vertex centre `v` is the cone over the
link cycle `L d₀, A d₀, L d₁, A d₁, …`. Sending `v` to the origin, the port `L dᵢ` to the
`i`-th unit vector `(1,0),(0,1),(-1,0),(0,-1)` and `A dᵢ` to the corner between the `i`-th and
`(i+1)`-st unit vectors, and extending linearly on each triangle, identifies the open star
(the points with positive `v`-coordinate) with the open unit square. The inverse is given by
explicit continuous formulas in the two coordinates. The radial segments from `v` to `L d₀`
and `L d₂` go to the horizontal axis, those to `L d₁` and `L d₃` to the vertical axis.
-/

namespace HananiTutteGenusThree.Upper

open HananiTutteGenusThree.Ribbon
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set

set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {D V E F : Type} [DecidableEq D] [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype D] [Fintype V] [Fintype E] [Fintype F] (R : RibbonData D V E F)

local notation "Pt" => RibbonData.Point D V E F

/-- Points of a polyhedron with prescribed barycentric coordinates on one face. -/
theorem exists_poly_of_weights (K : PreAbstractSimplicialComplex Pt) {s : Finset Pt}
    (hs : s ∈ K) (f : Pt →₀ ℝ) (hnn : ∀ w, 0 ≤ f w) (hsupp : f.support ⊆ s)
    (hsum : ∑ w ∈ s, f w = 1) : ∃ x : Poly K, x.val.val = f := by
  have hf : f = ∑ w ∈ s, f w • Finsupp.single w (1:ℝ) := by
    ext u
    rw [Finset.sum_apply']
    simp only [Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hu
    · rfl
    · exact Finsupp.notMem_support_iff.1 (fun h => hu (hsupp h))
  have hne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with h|h
    · rw [h] at hsum; simp at hsum
    · exact h
  have hconv : f ∈ convexHull ℝ (s.image (fun v => Finsupp.single v (1:ℝ)) : Set (Pt →₀ ℝ)) := by
    rw [hf]
    exact (convex_convexHull ℝ _).sum_mem (fun w _ => hnn w) hsum
      (fun w hw => subset_convexHull ℝ _ (by simp only [Finset.coe_image]; exact ⟨w,hw,rfl⟩))
  have hz : f ∈ (standardGeometricComplex (⊤ : AbstractSimplicialComplex Pt)).space := by
    apply mem_realization_iff.2
    refine ⟨s,by change s.Nonempty; exact hne,?_⟩
    convert hconv using 1
    ext w
    simp [Finset.mem_image]
  have hfne : f.support.Nonempty := by
    by_contra h
    have h0 : f = 0 := Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 h)
    rw [h0] at hsum; simp at hsum
  exact ⟨⟨⟨f,hz⟩,(K.isRelLowerSet_faces hs).2 hsupp hfne⟩,rfl⟩

/-- Every face through a vertex centre lies in one of the two triangles of a dart at that
vertex. -/
theorem face_at_vertex {s : Finset Pt} (hs : s ∈ R.surface) {y : V}
    (hy : RibbonData.Point.vertex y ∈ s) : ∃ d, R.vertex d = y ∧
      (s ⊆ {.vertex y,.l d,.r d} ∨ s ⊆ {.vertex y,.r d,.l (R.next d)}) := by
  obtain ⟨-,k,d,hsub⟩ := (R.mem_surface s).1 hs
  have hv := hsub hy
  fin_cases k
  · have hv' : y = R.vertex d := by simpa [RibbonData.triangle,RibbonData.triple] using hv
    subst hv'
    exact ⟨d,rfl,.inl hsub⟩
  · have hv' : y = R.vertex d := by simpa [RibbonData.triangle,RibbonData.triple] using hv
    subst hv'
    exact ⟨d,rfl,.inr hsub⟩
  all_goals simp [RibbonData.triangle,RibbonData.triple] at hv

/-- A vertex of degree four with its darts in rotation order. -/
structure Deg4 (x₀ : V) where
  d : Fin 4 → D
  inj : Function.Injective d
  next : ∀ i, R.next (d i) = d (i+1)
  vert : ∀ i, R.vertex (d i) = x₀
  all : ∀ a, R.vertex a = x₀ → ∃ i, a = d i

namespace Deg4

variable {R} {x₀ : V} (S : Deg4 R x₀)

/-- The same vertex with the rotation started at the next dart. -/
def rot : Deg4 R x₀ where
  d i := S.d (i+1)
  inj i j h := add_right_cancel (S.inj h)
  next i := by rw [S.next]
  vert i := S.vert _
  all a ha := by
    obtain ⟨i,rfl⟩ := S.all a ha
    exact ⟨i-1,by simp⟩

def vP : Pt := .vertex (R.vertex (S.d 0))

theorem vP_eq : S.vP = .vertex x₀ := by simp [vP,S.vert]
def lP (i : Fin 4) : Pt := .l (S.d i)
def aP (i : Fin 4) : Pt := .r (S.d i)

theorem lP_inj {i j : Fin 4} : S.lP i = S.lP j ↔ i = j := by
  simp [lP,S.inj.eq_iff]
theorem aP_inj {i j : Fin 4} : S.aP i = S.aP j ↔ i = j := by
  simp [aP,S.inj.eq_iff]

/-- The faces of the star of the vertex. -/
theorem face_in_star {s : Finset Pt} (hs : s ∈ R.surface) (hv : S.vP ∈ s) :
    ∃ i, s ⊆ {S.vP,S.lP i,S.aP i} ∨ s ⊆ {S.vP,S.aP i,S.lP (i+1)} := by
  obtain ⟨d,hd,h⟩ := face_at_vertex R hs hv
  rw [S.vert 0] at hd h
  obtain ⟨i,rfl⟩ := S.all d hd
  refine ⟨i,?_⟩
  rw [S.next] at h
  simpa [vP,lP,aP,S.vert] using h

/-- The linear chart on coordinates. -/
def chartVec (f : Pt → ℝ) : ℝ × ℝ :=
  (f (S.lP 0) - f (S.lP 2) + f (S.aP 0) - f (S.aP 1) - f (S.aP 2) + f (S.aP 3),
   f (S.lP 1) - f (S.lP 3) + f (S.aP 0) + f (S.aP 1) - f (S.aP 2) - f (S.aP 3))

/-- A combination of the nine points of the closed star. -/
noncomputable def star9 (cv l0 l1 l2 l3 a0 a1 a2 a3 : ℝ) : Pt →₀ ℝ :=
  Finsupp.single S.vP cv + Finsupp.single (S.lP 0) l0 + Finsupp.single (S.lP 1) l1 +
    Finsupp.single (S.lP 2) l2 + Finsupp.single (S.lP 3) l3 + Finsupp.single (S.aP 0) a0 +
    Finsupp.single (S.aP 1) a1 + Finsupp.single (S.aP 2) a2 + Finsupp.single (S.aP 3) a3

end Deg4

/-! ## The inverse formulas -/

def cv (p : ℝ × ℝ) : ℝ := 1 - max |p.1| |p.2|
def cl0 (p : ℝ × ℝ) : ℝ := max 0 (p.1 - |p.2|)
def cl1 (p : ℝ × ℝ) : ℝ := max 0 (p.2 - |p.1|)
def cl2 (p : ℝ × ℝ) : ℝ := max 0 (-p.1 - |p.2|)
def cl3 (p : ℝ × ℝ) : ℝ := max 0 (-p.2 - |p.1|)
def ca0 (p : ℝ × ℝ) : ℝ := max 0 (min p.1 p.2)
def ca1 (p : ℝ × ℝ) : ℝ := max 0 (min (-p.1) p.2)
def ca2 (p : ℝ × ℝ) : ℝ := max 0 (min (-p.1) (-p.2))
def ca3 (p : ℝ × ℝ) : ℝ := max 0 (min p.1 (-p.2))

theorem continuous_coefs : Continuous cv ∧ Continuous cl0 ∧ Continuous cl1 ∧ Continuous cl2 ∧
    Continuous cl3 ∧ Continuous ca0 ∧ Continuous ca1 ∧ Continuous ca2 ∧ Continuous ca3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold cv; fun_prop
  · unfold cl0; fun_prop
  · unfold cl1; fun_prop
  · unfold cl2; fun_prop
  · unfold cl3; fun_prop
  · unfold ca0; fun_prop
  · unfold ca1; fun_prop
  · unfold ca2; fun_prop
  · unfold ca3; fun_prop

/-- Tactic for the piecewise linear identities. -/
macro "pl_arith" : tactic =>
  `(tactic| (simp only [cv,cl0,cl1,cl2,cl3,ca0,ca1,ca2,ca3,max_def,min_def,abs_eq_max_neg]
    <;> split_ifs <;> linarith))

namespace Deg4

variable {R} {x₀ : V} (S : Deg4 R x₀)

/-- The point of the closed star with the inverse coordinates of `p`. -/
noncomputable def rho (p : ℝ × ℝ) : Pt →₀ ℝ :=
  S.star9 (cv p) (cl0 p) (cl1 p) (cl2 p) (cl3 p) (ca0 p) (ca1 p) (ca2 p) (ca3 p)

theorem ne_facts : S.vP ≠ S.lP 0 ∧ S.vP ≠ S.lP 1 ∧ S.vP ≠ S.lP 2 ∧ S.vP ≠ S.lP 3 ∧
    S.vP ≠ S.aP 0 ∧ S.vP ≠ S.aP 1 ∧ S.vP ≠ S.aP 2 ∧ S.vP ≠ S.aP 3 := by
  simp [vP,lP,aP]

theorem la_ne (i j : Fin 4) : S.lP i ≠ S.aP j := by simp [lP,aP]

theorem single_eval (a b : Pt) (c : ℝ) : Finsupp.single a c b = if a = b then c else 0 :=
  Finsupp.single_apply

/-- Evaluation of a star combination. -/
theorem star9_apply (cv l0 l1 l2 l3 a0 a1 a2 a3 : ℝ) (w : Pt) :
    S.star9 cv l0 l1 l2 l3 a0 a1 a2 a3 w =
      (if S.vP = w then cv else 0) + (if S.lP 0 = w then l0 else 0) +
      (if S.lP 1 = w then l1 else 0) + (if S.lP 2 = w then l2 else 0) +
      (if S.lP 3 = w then l3 else 0) + (if S.aP 0 = w then a0 else 0) +
      (if S.aP 1 = w then a1 else 0) + (if S.aP 2 = w then a2 else 0) +
      (if S.aP 3 = w then a3 else 0) := by
  simp only [star9,Finsupp.add_apply,Finsupp.single_apply]

@[simp] theorem vP_ne_lP (i : Fin 4) : S.vP ≠ S.lP i := by simp [vP,lP]
@[simp] theorem vP_ne_aP (i : Fin 4) : S.vP ≠ S.aP i := by simp [vP,aP]
@[simp] theorem lP_ne_vP (i : Fin 4) : S.lP i ≠ S.vP := by simp [vP,lP]
@[simp] theorem aP_ne_vP (i : Fin 4) : S.aP i ≠ S.vP := by simp [vP,aP]
@[simp] theorem lP_ne_aP (i j : Fin 4) : S.lP i ≠ S.aP j := by simp [lP,aP]
@[simp] theorem aP_ne_lP (i j : Fin 4) : S.aP i ≠ S.lP j := by simp [lP,aP]
@[simp] theorem lP_eq_iff (i j : Fin 4) : S.lP i = S.lP j ↔ i = j := S.lP_inj
@[simp] theorem aP_eq_iff (i j : Fin 4) : S.aP i = S.aP j ↔ i = j := S.aP_inj

theorem chartVec_star9 (cv l0 l1 l2 l3 a0 a1 a2 a3 : ℝ) :
    S.chartVec (S.star9 cv l0 l1 l2 l3 a0 a1 a2 a3) =
      (l0 - l2 + a0 - a1 - a2 + a3,l1 - l3 + a0 + a1 - a2 - a3) := by
  simp [chartVec,star9_apply]

theorem rho_vP (p : ℝ × ℝ) : S.rho p S.vP = cv p := by
  simp [rho,star9_apply]

/-- Three-point decomposition of a finitely supported function. -/
theorem eq_three (f : Pt →₀ ℝ) {p q r : Pt} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : f.support ⊆ {p,q,r}) :
    f = Finsupp.single p (f p) + Finsupp.single q (f q) + Finsupp.single r (f r) := by
  ext w
  simp only [Finsupp.add_apply,Finsupp.single_apply]
  by_cases hp : p = w
  · subst hp; simp [Ne.symm hpq,Ne.symm hpr]
  by_cases hq : q = w
  · subst hq; simp [hp,Ne.symm hqr]
  by_cases hr : r = w
  · subst hr; simp [hp,hq]
  simp only [hp,hq,hr,ite_false,add_zero]
  apply Finsupp.notMem_support_iff.1
  intro hw
  have := h hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at this
  rcases this with h'|h'|h'
  · exact hp h'.symm
  · exact hq h'.symm
  · exact hr h'.symm

theorem sum_three (K : PreAbstractSimplicialComplex Pt) (u : Poly K) {p q r : Pt} (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) (h : u.val.val.support ⊆ {p,q,r}) :
    u.val.val p + u.val.val q + u.val.val r = 1 := by
  have hs := Realization.sum_eq_one _ u.val
  rw [Finsupp.sum_of_support_subset _ h _ (fun _ _ => rfl)] at hs
  rw [Finset.sum_insert (by simp [hpq,hpr]),Finset.sum_insert (by simp [hqr]),
    Finset.sum_singleton] at hs
  linarith

/-- The star triangles are faces. -/
theorem tri0_mem (i : Fin 4) : ({S.vP,S.lP i,S.aP i} : Finset Pt) ∈ R.surface := by
  have h := R.triangle_mem 0 (S.d i)
  simpa [RibbonData.triangle,RibbonData.triple,vP,lP,aP,S.vert] using h

theorem tri1_mem (i : Fin 4) : ({S.vP,S.aP i,S.lP (i+1)} : Finset Pt) ∈ R.surface := by
  have h := R.triangle_mem 1 (S.d i)
  simpa [RibbonData.triangle,RibbonData.triple,vP,lP,aP,S.vert,S.next] using h

/-- A point of a star triangle with prescribed weights. -/
theorem tri_point {X Y : Pt} (hs : ({S.vP,X,Y} : Finset Pt) ∈ R.surface) (hX : S.vP ≠ X)
    (hY : S.vP ≠ Y) (hXY : X ≠ Y) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a+b+c = 1) : ∃ u : Poly R.surface,
      u.val.val = Finsupp.single S.vP a + Finsupp.single X b + Finsupp.single Y c := by
  apply exists_poly_of_weights R.surface hs
  · intro w
    simp only [Finsupp.add_apply,Finsupp.single_apply]
    split_ifs <;> linarith
  · intro w hw
    simp only [Finsupp.mem_support_iff,Finsupp.add_apply,Finsupp.single_apply] at hw
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra hh
    push Not at hh
    apply hw
    simp [Ne.symm hh.1,Ne.symm hh.2.1,Ne.symm hh.2.2]
  · rw [Finset.sum_insert (by simp [hX,hY]),Finset.sum_insert (by simp [hXY]),
      Finset.sum_singleton]
    simp [Finsupp.add_apply,Finsupp.single_apply,hX,hY,hXY,Ne.symm hX,Ne.symm hY,Ne.symm hXY]
    linarith

/-- On each star triangle, the inverse formulas recover the coordinates. -/
theorem rho_tri0 (i : Fin 4) (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1) :
    let f := Finsupp.single S.vP a + Finsupp.single (S.lP i) b + Finsupp.single (S.aP i) c
    f = S.rho (S.chartVec f) := by
  intro f
  fin_cases i
  · have hf : f = S.star9 a b 0 0 0 c 0 0 0 := by
      simp [f,star9]
    rw [hf,chartVec_star9,rho]
    congr 1 <;> pl_arith
  · have hf : f = S.star9 a 0 b 0 0 0 c 0 0 := by
      simp [f,star9]
    rw [hf,chartVec_star9,rho]
    congr 1 <;> pl_arith
  · have hf : f = S.star9 a 0 0 b 0 0 0 c 0 := by
      simp [f,star9]
    rw [hf,chartVec_star9,rho]
    congr 1 <;> pl_arith
  · have hf : f = S.star9 a 0 0 0 b 0 0 0 c := by
      simp [f,star9]
    rw [hf,chartVec_star9,rho]
    congr 1 <;> pl_arith

theorem rho_tri1 (i : Fin 4) (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1) :
    let f := Finsupp.single S.vP a + Finsupp.single (S.aP i) b + Finsupp.single (S.lP (i+1)) c
    f = S.rho (S.chartVec f) := by
  intro f
  fin_cases i
  · have hf : f = S.star9 a 0 c 0 0 b 0 0 0 := by
      first | (simp [f,star9]; done) | (simp [f,star9]; abel)
    rw [hf,chartVec_star9,rho]
    congr 1 <;> pl_arith
  · have hf : f = S.star9 a 0 0 c 0 0 b 0 0 := by
      first | (simp [f,star9]; done) | (simp [f,star9]; abel)
    rw [hf,chartVec_star9,rho]
    congr 1 <;> pl_arith
  · have hf : f = S.star9 a 0 0 0 c 0 0 b 0 := by
      first | (simp [f,star9]; done) | (simp [f,star9]; abel)
    rw [hf,chartVec_star9,rho]
    congr 1 <;> pl_arith
  · have hf : f = S.star9 a c 0 0 0 0 0 0 b := by
      first | (simp [f,star9]; done) | (simp [f,star9]; abel)
    rw [hf,chartVec_star9,rho]
    congr 1 <;> pl_arith

/-- In the open star, the coordinates are the inverse formulas of the chart. -/
theorem coords_eq_rho (u : Poly R.surface) (hu : 0 < u.val.val S.vP) :
    u.val.val = S.rho (S.chartVec u.val.val) := by
  have hsupp : u.val.val.support ∈ R.surface := u.prop
  have hv : S.vP ∈ u.val.val.support := Finsupp.mem_support_iff.2 hu.ne'
  have hnn := fun w => Realization.nonneg _ u.val w
  obtain ⟨i,hT|hT⟩ := S.face_in_star hsupp hv
  · have he := eq_three u.val.val (S.vP_ne_lP i) (S.vP_ne_aP i) (S.lP_ne_aP i i) hT
    have hs := sum_three R.surface u (S.vP_ne_lP i) (S.vP_ne_aP i) (S.lP_ne_aP i i) hT
    rw [he]
    exact S.rho_tri0 i _ _ _ (hnn _) (hnn _) hs
  · have he := eq_three u.val.val (S.vP_ne_aP i) (S.vP_ne_lP (i+1)) (S.aP_ne_lP i (i+1)) hT
    have hs := sum_three R.surface u (S.vP_ne_aP i) (S.vP_ne_lP (i+1)) (S.aP_ne_lP i (i+1)) hT
    rw [he]
    exact S.rho_tri1 i _ _ _ (hnn _) (hnn _) hs

/-- Every point of the open square is the chart image of a point of the open star. -/
theorem exists_pre (p : ℝ × ℝ) (hp1 : |p.1| < 1) (hp2 : |p.2| < 1) :
    ∃ u : Poly R.surface, 0 < u.val.val S.vP ∧ S.chartVec u.val.val = p := by
  rw [abs_lt] at hp1 hp2
  obtain ⟨hp1,hp1'⟩ := hp1
  obtain ⟨hp2,hp2'⟩ := hp2
  rcases le_total 0 p.1 with h1|h1 <;> rcases le_total 0 p.2 with h2|h2
  · rcases le_total p.2 p.1 with h3|h3
    ·
      obtain ⟨u,hu⟩ := S.tri_point (S.tri0_mem 0) (S.vP_ne_lP 0) (S.vP_ne_aP 0) (S.lP_ne_aP 0 0)
        (1-p.1) (p.1-p.2) (p.2)
        (by linarith) (by linarith) (by linarith) (by ring)
      refine ⟨u,by rw [hu]; simp [Finsupp.add_apply,Finsupp.single_apply]; linarith,?_⟩
      rw [hu]
      apply Prod.ext <;> simp [chartVec,Finsupp.add_apply,Finsupp.single_apply] <;> ring
    ·
      obtain ⟨u,hu⟩ := S.tri_point (S.tri1_mem 0) (S.vP_ne_aP 0) (S.vP_ne_lP (0+1))
        (S.aP_ne_lP 0 (0+1))
        (1-p.2) (p.1) (p.2-p.1)
        (by linarith) (by linarith) (by linarith) (by ring)
      refine ⟨u,by rw [hu]; simp [Finsupp.add_apply,Finsupp.single_apply]; linarith,?_⟩
      rw [hu]
      apply Prod.ext <;> simp [chartVec,Finsupp.add_apply,Finsupp.single_apply] <;> ring
  · rcases le_total p.1 (-p.2) with h3|h3
    ·
      obtain ⟨u,hu⟩ := S.tri_point (S.tri0_mem 3) (S.vP_ne_lP 3) (S.vP_ne_aP 3) (S.lP_ne_aP 3 3)
        (1+p.2) (-p.2-p.1) (p.1)
        (by linarith) (by linarith) (by linarith) (by ring)
      refine ⟨u,by rw [hu]; simp [Finsupp.add_apply,Finsupp.single_apply]; linarith,?_⟩
      rw [hu]
      apply Prod.ext <;> simp [chartVec,Finsupp.add_apply,Finsupp.single_apply] <;> ring
    ·
      obtain ⟨u,hu⟩ := S.tri_point (S.tri1_mem 3) (S.vP_ne_aP 3) (S.vP_ne_lP (3+1))
        (S.aP_ne_lP 3 (3+1))
        (1-p.1) (-p.2) (p.1+p.2)
        (by linarith) (by linarith) (by linarith) (by ring)
      refine ⟨u,by rw [hu]; simp [Finsupp.add_apply,Finsupp.single_apply]; linarith,?_⟩
      rw [hu]
      apply Prod.ext <;> simp [chartVec,Finsupp.add_apply,Finsupp.single_apply] <;> ring
  · rcases le_total (-p.1) p.2 with h3|h3
    ·
      obtain ⟨u,hu⟩ := S.tri_point (S.tri0_mem 1) (S.vP_ne_lP 1) (S.vP_ne_aP 1) (S.lP_ne_aP 1 1)
        (1-p.2) (p.2+p.1) (-p.1)
        (by linarith) (by linarith) (by linarith) (by ring)
      refine ⟨u,by rw [hu]; simp [Finsupp.add_apply,Finsupp.single_apply]; linarith,?_⟩
      rw [hu]
      apply Prod.ext <;> simp [chartVec,Finsupp.add_apply,Finsupp.single_apply] <;> ring
    ·
      obtain ⟨u,hu⟩ := S.tri_point (S.tri1_mem 1) (S.vP_ne_aP 1) (S.vP_ne_lP (1+1))
        (S.aP_ne_lP 1 (1+1))
        (1+p.1) (p.2) (-p.1-p.2)
        (by linarith) (by linarith) (by linarith) (by ring)
      refine ⟨u,by rw [hu]; simp [Finsupp.add_apply,Finsupp.single_apply]; linarith,?_⟩
      rw [hu]
      apply Prod.ext <;> simp [chartVec,Finsupp.add_apply,Finsupp.single_apply] <;> ring
  · rcases le_total (-p.2) (-p.1) with h3|h3
    ·
      obtain ⟨u,hu⟩ := S.tri_point (S.tri0_mem 2) (S.vP_ne_lP 2) (S.vP_ne_aP 2) (S.lP_ne_aP 2 2)
        (1+p.1) (-p.1+p.2) (-p.2)
        (by linarith) (by linarith) (by linarith) (by ring)
      refine ⟨u,by rw [hu]; simp [Finsupp.add_apply,Finsupp.single_apply]; linarith,?_⟩
      rw [hu]
      apply Prod.ext <;> simp [chartVec,Finsupp.add_apply,Finsupp.single_apply] <;> ring
    ·
      obtain ⟨u,hu⟩ := S.tri_point (S.tri1_mem 2) (S.vP_ne_aP 2) (S.vP_ne_lP (2+1))
        (S.aP_ne_lP 2 (2+1))
        (1+p.2) (-p.1) (-p.2+p.1)
        (by linarith) (by linarith) (by linarith) (by ring)
      refine ⟨u,by rw [hu]; simp [Finsupp.add_apply,Finsupp.single_apply]; linarith,?_⟩
      rw [hu]
      apply Prod.ext <;> simp [chartVec,Finsupp.add_apply,Finsupp.single_apply] <;> ring

/-! ## The chart -/

/-- The open star of the vertex centre. -/
def openStar : Set (Poly R.surface) := {u | 0 < u.val.val S.vP}

theorem continuous_coordAt (w : Pt) : Continuous fun u : Poly R.surface => u.val.val w :=
  (continuous_apply w).comp (coord_closedEmbedding R.surface).continuous

theorem isOpen_openStar : IsOpen S.openStar :=
  isOpen_lt continuous_const (continuous_coordAt (R := R) S.vP)

theorem continuous_chartVec : Continuous fun u : Poly R.surface => S.chartVec u.val.val := by
  have h := fun w => continuous_coordAt (R := R) w
  unfold chartVec
  fun_prop

theorem rho_apply_continuous (w : Pt) : Continuous fun p : ℝ × ℝ => S.rho p w := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := continuous_coefs
  have hi : ∀ (c : Prop) [Decidable c] (g : ℝ × ℝ → ℝ), Continuous g →
      Continuous fun p => if c then g p else 0 := by
    intro c _ g hg
    split_ifs
    · exact hg
    · exact continuous_const
  simp only [rho,star9_apply]
  refine (((((((((hi _ _ h0).add (hi _ _ h1)).add (hi _ _ h2)).add (hi _ _ h3)).add
    (hi _ _ h4)).add (hi _ _ h5)).add (hi _ _ h6)).add (hi _ _ h7)).add (hi _ _ h8))

theorem ball_iff (p : ℝ × ℝ) : p ∈ Metric.ball (0 : ℝ × ℝ) 1 ↔ |p.1| < 1 ∧ |p.2| < 1 := by
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  simp

theorem chart_mem (u : S.openStar) : S.chartVec u.val.val.val ∈ Metric.ball (0 : ℝ × ℝ) 1 := by
  have h := S.coords_eq_rho u.val u.prop
  have hv := congrArg (fun f : Pt →₀ ℝ => f S.vP) h
  simp only [rho_vP,cv] at hv
  have hu : 0 < u.val.val.val S.vP := u.prop
  rw [ball_iff]
  constructor <;> [skip; skip] <;>
    linarith [le_max_left |(S.chartVec u.val.val.val).1| |(S.chartVec u.val.val.val).2|,
      le_max_right |(S.chartVec u.val.val.val).1| |(S.chartVec u.val.val.val).2|]

noncomputable def pre (p : Metric.ball (0 : ℝ × ℝ) 1) : Poly R.surface :=
  Classical.choose (S.exists_pre p.val ((ball_iff _).1 p.prop).1 ((ball_iff _).1 p.prop).2)

theorem pre_spec (p : Metric.ball (0 : ℝ × ℝ) 1) :
    0 < (S.pre p).val.val S.vP ∧ S.chartVec (S.pre p).val.val = p.val :=
  Classical.choose_spec (S.exists_pre p.val ((ball_iff _).1 p.prop).1 ((ball_iff _).1 p.prop).2)

theorem pre_coords (p : Metric.ball (0 : ℝ × ℝ) 1) : (S.pre p).val.val = S.rho p.val := by
  rw [S.coords_eq_rho _ (S.pre_spec p).1,(S.pre_spec p).2]

theorem poly_ext {u u' : Poly R.surface} (h : u.val.val = u'.val.val) : u = u' :=
  Subtype.ext (Subtype.ext h)

/-- **The vertex-star chart**: the open star is homeomorphic to the open unit square. -/
noncomputable def chart : S.openStar ≃ₜ Metric.ball (0 : ℝ × ℝ) 1 where
  toFun u := ⟨S.chartVec u.val.val.val,S.chart_mem u⟩
  invFun p := ⟨S.pre p,(S.pre_spec p).1⟩
  left_inv u := by
    apply Subtype.ext
    apply poly_ext
    rw [S.pre_coords,S.coords_eq_rho u.val u.prop]
  right_inv p := Subtype.ext (S.pre_spec p).2
  continuous_toFun := (S.continuous_chartVec.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (coord_closedEmbedding R.surface).isEmbedding.continuous_iff.2
    apply continuous_pi
    intro w
    have h : (fun p : Metric.ball (0 : ℝ × ℝ) 1 => coord R.surface (S.pre p) w) =
        (fun p : ℝ × ℝ => S.rho p w) ∘ Subtype.val := by
      funext p
      change (S.pre p).val.val w = _
      rw [S.pre_coords]
      rfl
    change Continuous fun p => coord R.surface (S.pre p) w
    rw [h]
    exact (S.rho_apply_continuous w).comp continuous_subtype_val

theorem chart_apply (u : S.openStar) : (S.chart u : ℝ × ℝ) = S.chartVec u.val.val.val := rfl

theorem site_mem : vertexSite R x₀ ∈ S.openStar := by
  change 0 < (vertexSite R x₀).val.val S.vP
  rw [vertexSite_eq_single,S.vP_eq]
  simp

theorem chart_site : (S.chart ⟨vertexSite R x₀,S.site_mem⟩ : ℝ × ℝ) = 0 := by
  rw [chart_apply]
  change S.chartVec (vertexSite R x₀).val.val = 0
  rw [vertexSite_eq_single,← S.vP_eq]
  simp [chartVec,Finsupp.single_apply]

/-- The points of the open star on the segments to `L d₀` and `L d₂` are those on the
horizontal axis. -/
theorem trace_horizontal (u : S.openStar) :
    (∀ w, w ∉ ({S.vP,S.lP 0,S.lP 2} : Finset Pt) → u.val.val.val w = 0) ↔
      (S.chart u : ℝ × ℝ).2 = 0 := by
  rw [chart_apply]
  constructor
  · intro h
    have z := fun w hw => h w hw
    simp only [chartVec]
    rw [z (S.lP 1) (by simp),z (S.lP 3) (by simp),z (S.aP 0) (by simp),z (S.aP 1) (by simp),
      z (S.aP 2) (by simp),z (S.aP 3) (by simp)]
    ring
  · intro h2 w hw
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
    obtain ⟨h1,h3,h4⟩ := hw
    rw [S.coords_eq_rho u.val u.prop]
    set p := S.chartVec u.val.val.val
    have e1 : cl1 p = 0 := by pl_arith
    have e3 : cl3 p = 0 := by pl_arith
    have a0 : ca0 p = 0 := by pl_arith
    have a1 : ca1 p = 0 := by pl_arith
    have a2 : ca2 p = 0 := by pl_arith
    have a3 : ca3 p = 0 := by pl_arith
    simp [rho,star9_apply,e1,e3,a0,a1,a2,a3,Ne.symm h1,Ne.symm h3,Ne.symm h4]

/-- The points of the open star on the segments to `L d₁` and `L d₃` are those on the
vertical axis. -/
theorem trace_vertical (u : S.openStar) :
    (∀ w, w ∉ ({S.vP,S.lP 1,S.lP 3} : Finset Pt) → u.val.val.val w = 0) ↔
      (S.chart u : ℝ × ℝ).1 = 0 := by
  rw [chart_apply]
  constructor
  · intro h
    have z := fun w hw => h w hw
    simp only [chartVec]
    rw [z (S.lP 0) (by simp),z (S.lP 2) (by simp),z (S.aP 0) (by simp),z (S.aP 1) (by simp),
      z (S.aP 2) (by simp),z (S.aP 3) (by simp)]
    ring
  · intro h2 w hw
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
    obtain ⟨h1,h3,h4⟩ := hw
    rw [S.coords_eq_rho u.val u.prop]
    set p := S.chartVec u.val.val.val
    have e0 : cl0 p = 0 := by pl_arith
    have e2 : cl2 p = 0 := by pl_arith
    have a0 : ca0 p = 0 := by pl_arith
    have a1 : ca1 p = 0 := by pl_arith
    have a2 : ca2 p = 0 := by pl_arith
    have a3 : ca3 p = 0 := by pl_arith
    simp [rho,star9_apply,e0,e2,a0,a1,a2,a3,Ne.symm h1,Ne.symm h3,Ne.symm h4]

end Deg4

end HananiTutteGenusThree.Upper
