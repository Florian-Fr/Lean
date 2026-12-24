module

public import TopComb.EquivariantHomotopy.TorusRep.PolydiscExtension

/-!
# Equivariant maps on the unit sphere of a sum of characters

Let `χ₁, …, χ_m` be characters of a compact abelian group `T`, each of which maps `T` onto the
circle. The boundary `S` of the polydisc is the unit sphere of `ℂ_{χ₁} ⊕ ⋯ ⊕ ℂ_{χ_m}` for the
maximum norm. A `T`-map `∂D^q × S → Y` extends to `D^q × S` if the fixed sets of `Y` are
sufficiently connected. For `q = 0` this gives a `T`-map `S → Y`, for `q = 1` a `T`-homotopy between
two such maps.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

variable {T : Type*} [CommGroup T] [TopologicalSpace T] {m : ℕ}

/-- The boundary of the polydisc: the unit sphere for the maximum norm. -/
def PolySphere (χ : Fin m → T →ₜ* Circle) : Type := {w : Poly χ // ∃ i, size w i = 1}

section Sphere

variable (χ : Fin m → T →ₜ* Circle)

instance : TopologicalSpace (PolySphere χ) :=
  inferInstanceAs (TopologicalSpace {w : Poly χ // ∃ i, size w i = 1})

instance : T2Space (PolySphere χ) := inferInstanceAs (T2Space {w : Poly χ // ∃ i, size w i = 1})

theorem isClosed_polySphere : IsClosed {w : Poly χ | ∃ i, size w i = 1} := by
  have h : {w : Poly χ | ∃ i, size w i = 1} = ⋃ i, {w | size w i = 1} := by ext; simp
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_size i) continuous_const

instance : CompactSpace (PolySphere χ) :=
  isCompact_iff_compactSpace.mp (isClosed_polySphere χ).isCompact

instance : MulAction T (PolySphere χ) where
  smul g w := ⟨g • w.1, w.2.imp fun i h => (size_smul g w.1 i).trans h⟩
  one_smul w := Subtype.ext (one_smul T w.1)
  mul_smul g g' w := Subtype.ext (mul_smul g g' w.1)

instance : ContinuousSMul T (PolySphere χ) :=
  ⟨((continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) :
    Continuous fun p : T × PolySphere χ => p.1 • p.2.1).subtype_mk _⟩

end Sphere

/-- The union of `{1} × D^q × P` and `I × D^q × S`, a fundamental set for the sphere in one more
variable. -/
abbrev FundamentalSet (q : ℕ) (χ : Fin m → T →ₜ* Circle) : Type :=
  {c : I × Triv (CubeDisk q) × Poly χ // c.1 = 1 ∨ ∃ i, size c.2.2 i = 1}

/-- The bottom and the sides of the cylinder over the cube. -/
abbrev CylinderSides (q : ℕ) : Type :=
  {p : I × CubeDisk q // p.1 = 0 ∨ p.2 ∈ CubeDisk.boundary q}

/-- The cylinder over the cube retracts onto its bottom and its sides. -/
theorem exists_retraction (q : ℕ) : ∃ ρ : C(I × CubeDisk q, CylinderSides q),
      ∀ p, (p.1 = 0 ∨ p.2 ∈ CubeDisk.boundary q) → (ρ p).1 = p := by
  let f : C(CubeDisk q, CylinderSides q) :=
    ⟨fun u => ⟨(0, u), .inl rfl⟩, by fun_prop⟩
  let k : C(I × CubeDisk.boundary q, CylinderSides q) :=
    ⟨fun p => ⟨(p.1, p.2), .inr p.2.2⟩, by fun_prop⟩
  obtain ⟨G, h₀, h₁⟩ := TauCeti.hasHomotopyExtensionProperty_iff.mp
    (hasHomotopyExtensionProperty_cubeDisk_boundary q) f k fun _ => rfl
  refine ⟨G, ?_⟩
  rintro ⟨t, u⟩ (rfl | h)
  · exact congrArg Subtype.val (h₀ u)
  · exact congrArg Subtype.val (h₁ t ⟨u, h⟩)

/-- Functions on a union of two closed sets. -/
theorem exists_glue {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {A B : Set Z}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : ∀ z, z ∈ A ∨ z ∈ B) (f : C(A, Y)) (g : C(B, Y))
    (hfg : ∀ z (h : z ∈ A) (h' : z ∈ B), f ⟨z, h⟩ = g ⟨z, h'⟩) :
    ∃ F : C(Z, Y), (∀ z (h : z ∈ A), F z = f ⟨z, h⟩) ∧ ∀ z (h : z ∈ B), F z = g ⟨z, h⟩ := by
  classical
  let F : Z → Y := fun z => if h : z ∈ A then f ⟨z, h⟩ else g ⟨z, (hAB z).resolve_left h⟩
  have h₁ (z : Z) (h : z ∈ A) : F z = f ⟨z, h⟩ := dite_eq_left h
  have h₂ (z : Z) (h : z ∈ B) : F z = g ⟨z, h⟩ := by
    by_cases h' : z ∈ A
    · rw [h₁ z h', hfg z h' h]
    · exact dite_eq_right h'
  refine ⟨⟨F, ?_⟩, h₁, h₂⟩
  rw [← continuousOn_univ, ← eq_univ_of_forall (s := A ∪ B) hAB]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB <;>
    rw [continuousOn_iff_continuous_domRestrict]
  · exact f.continuous.congr fun z => (h₁ z z.2).symm
  · exact g.continuous.congr fun z => (h₂ z z.2).symm

variable [CompactSpace T] {Y : Type*} [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y]

/-- **Extension over the sphere.** A `T`-map `∂D^q × S → Y` extends to `D^q × S`. -/
theorem extends_sphere (χ : Fin m → T →ₜ* Circle) (hχ : ∀ i, Function.Surjective (χ i)) (q : ℕ)
    (hY : ∀ L : Subgroup T, IsClosed (L : Set T) → 0 < count χ L → ∀ p, p + 2 ≤ q + 2 * count χ L →
      DiskExtension (fixedPoints L Y) p) :
    Extends (⊤ : Subgroup T) (Triv (CubeDisk q) × PolySphere χ)
      {p | p.1 ∈ CubeDisk.boundary q} Y := by
  induction m with
  | zero =>
    intro f _ _
    have h (p : Triv (CubeDisk q) × PolySphere χ) : False := p.2.2.elim fun i _ => i.elim0
    exact ⟨⟨f, continuous_iff_continuousAt.mpr fun p => (h p).elim⟩, fun _ _ p => (h p).elim,
      fun _ _ => rfl⟩
  | succ m ih =>
    intro f hf hfT
    let χ' : Fin m → T →ₜ* Circle := fun i => χ i.succ
    let K : Subgroup T := (χ 0).toMonoidHom.ker
    have hK : IsClosed (K : Set T) := isClosed_singleton.preimage (χ 0).continuous
    have hle (L : Subgroup T) : count χ' L ≤ count χ L := by
      rw [count_succ]; exact Nat.le_add_left _ _
    have hlt (L : Subgroup T) (hL : L ≤ K) : count χ L = 1 + count χ' L := by
      classical
      rw [count_succ, ite_eq_left hL]
    let Q := Triv (CubeDisk q)
    -- the map `(r, w) ↦ (r, w)` from `I × S'` and from `1 × P'` to `S`
    let j (r : I) (w : Poly χ') : Poly χ := Fin.cons (ray r) w
    have hj : Continuous fun p : I × Poly χ' => j p.1 p.2 :=
      Continuous.finCons (A := fun i => CharDisc (χ i)) (continuous_ray.comp continuous_fst)
        continuous_snd
    have hj₀ (r : I) (w : Poly χ') : size (j r w) 0 = r := norm_ray r
    have hjs (r : I) (w : Poly χ') (i : Fin m) : size (j r w) i.succ = size w i := rfl
    have hjm (r : I) (w : Poly χ') : (∃ i, size (j r w) i = 1) ↔ r = 1 ∨ ∃ i, size w i = 1 := by
      rw [Fin.exists_fin_succ, hj₀]
      exact or_congr_left ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
    have hjg (g : T) (r : I) (w : Poly χ') (h : r = 0 ∨ g ∈ K) : g • j r w = j r (g • w) := by
      refine funext fun i => Fin.cases ?_ (fun _ => rfl) i
      change rot (χ 0 g) (ray r) = ray r
      rcases h with rfl | h
      · rw [ray_zero, rot_zero]
      · rw [show χ 0 g = 1 from h, rot_one]
    let J : C(I × PolySphere χ', PolySphere χ) :=
      ⟨fun p => ⟨j p.1 p.2.1, (hjm _ _).mpr (.inr p.2.2)⟩,
        (hj.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    let J₁ : C(Poly χ', PolySphere χ) :=
      ⟨fun w => ⟨j 1 w, (hjm _ _).mpr (.inl rfl)⟩,
        (hj.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    have hJ (g : T) (r : I) (w : PolySphere χ') (h : r = 0 ∨ g ∈ K) :
        J (r, g • w) = g • J (r, w) := Subtype.ext (hjg g r w.1 h).symm
    have hJ₁ (g : T) (w : Poly χ') (h : g ∈ K) : J₁ (g • w) = g • J₁ w :=
      Subtype.ext (hjg g 1 w (.inr h)).symm
    -- the map on the points with first coordinate zero
    obtain ⟨F₀, hF₀, hF₀f⟩ := ih χ' (fun i => hχ i.succ) (fun L hL hc p hp =>
        hY L hL (hc.trans_le (hle L)) p (by have := hle L; omega)) (fun p => f (p.1, J (0, p.2)))
      (hf.comp (by fun_prop : Continuous fun p : Q × PolySphere χ' =>
        ((p.1, J ((0 : I), p.2)) : Q × PolySphere χ)).continuousOn fun p hp => hp)
      fun g _ p hp => by
        change f (p.1, J (0, g • p.2)) = g • f (p.1, J (0, p.2))
        rw [hJ g 0 _ (.inl rfl)]
        exact hfT g trivial (p.1, J (0, p.2)) hp
    -- the extension over `I × S'`
    obtain ⟨ρ, hρ⟩ := exists_retraction q
    have hfc : Continuous fun p : {u : Q // u ∈ CubeDisk.boundary q} × PolySphere χ =>
        f (p.1.1, p.2) := by
      refine hf.comp_continuous (f := fun p : {u : Q // u ∈ CubeDisk.boundary q} × PolySphere χ =>
        ((p.1.1, p.2) : Q × PolySphere χ)) ?_ fun p => p.1.2
      exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    obtain ⟨g, hg₀, hg₁⟩ := exists_glue (Z := CylinderSides q × PolySphere χ')
      (A := {p | p.1.1.1 = 0})
      (B := {p | p.1.1.2 ∈ CubeDisk.boundary q})
      (isClosed_singleton.preimage (by fun_prop))
      ((CubeDisk.isClosed_boundary q).preimage (by fun_prop)) (fun p => p.1.2)
      ⟨fun p => F₀ (p.1.1.1.2, p.1.2), F₀.continuous.comp ((by fun_prop :
        Continuous fun p : {p : CylinderSides q × PolySphere χ' // p.1.1.1 = 0} =>
          (p.1.1.1.2, p.1.2)))⟩
      ⟨fun p => f (p.1.1.1.2, J (p.1.1.1.1, p.1.2)), hfc.comp
        (f := fun p : {p : CylinderSides q × PolySphere χ' // p.1.1.2 ∈ CubeDisk.boundary q} =>
          ((⟨p.1.1.1.2, p.2⟩, J (p.1.1.1.1, p.1.2)) :
            {u : Q // u ∈ CubeDisk.boundary q} × PolySphere χ)) (by
          refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) ?_
          exact J.continuous.comp (by fun_prop))⟩ (by
        rintro ⟨⟨⟨r, u⟩, hz⟩, w⟩ (rfl : r = 0) h'
        exact hF₀f (u, w) h')
    let F₁ : C(I × Q × PolySphere χ', Y) :=
      ⟨fun p => g (ρ (p.1, p.2.1), p.2.2), g.continuous.comp ((ρ.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))⟩
    have hF₁₀ (u : Q) (w : PolySphere χ') : F₁ (0, u, w) = F₀ (u, w) := by
      have h := hρ (0, u) (.inl rfl)
      have h1 := hg₀ (ρ (0, u), w) (congrArg Prod.fst h)
      refine h1.trans (congrArg F₀ (Prod.ext (congrArg Prod.snd h) rfl))
    have hF₁f (r : I) (u : Q) (hu : u ∈ CubeDisk.boundary q) (w : PolySphere χ') :
        F₁ (r, u, w) = f (u, J (r, w)) := by
      have h := hρ (r, u) (.inr hu)
      have h1 := hg₁ (ρ (r, u), w) (by
        change (ρ (r, u)).1.2 ∈ CubeDisk.boundary q
        rw [h]; exact hu)
      refine h1.trans ?_
      change f ((ρ (r, u)).1.2, J ((ρ (r, u)).1.1, w)) = _
      rw [h]
    have hF₁K (h : T) (hh : h ∈ K) (p : I × Q × PolySphere χ') :
        F₁ (p.1, p.2.1, h • p.2.2) = h • F₁ p := by
      change g (ρ (p.1, p.2.1), h • p.2.2) = h • g (ρ (p.1, p.2.1), p.2.2)
      rcases (ρ (p.1, p.2.1)).2 with h' | h'
      · rw [hg₀ (_, h • p.2.2) h', hg₀ (_, p.2.2) h']
        exact hF₀ h trivial ((ρ (p.1, p.2.1)).1.2, p.2.2)
      · rw [hg₁ (_, h • p.2.2) h', hg₁ (_, p.2.2) h']
        change f (_, J (_, h • p.2.2)) = h • f (_, J (_, p.2.2))
        rw [hJ h _ _ (.inr hh)]
        exact hfT h trivial (_, J (_, p.2.2)) h'
    -- the extension over `1 × P'`
    let f₂ : Q × Poly χ' → Y := fun p =>
      open Classical in if h : ∃ i, size p.2 i = 1 then F₁ (1, p.1, ⟨p.2, h⟩) else f (p.1, J₁ p.2)
    have hf₂ (p : Q × Poly χ') (h : ∃ i, size p.2 i = 1) : f₂ p = F₁ (1, p.1, ⟨p.2, h⟩) :=
      dite_eq_left h
    have hf₂' (p : Q × Poly χ') (h : p.1 ∈ CubeDisk.boundary q) : f₂ p = f (p.1, J₁ p.2) := by
      by_cases h' : ∃ i, size p.2 i = 1
      · exact (hf₂ p h').trans (hF₁f 1 p.1 h _)
      · exact dite_eq_right h'
    obtain ⟨F₂, hF₂, hF₂f⟩ := extends_polydisc (Y := Y) χ' q hK (fun L hL hLK p hp =>
        hY L hL (by have := hlt L hLK; omega) p (by have := hlt L hLK; omega)) f₂ (by
      have c₀ : IsClosed {p : Q × Poly χ' | p.1 ∈ CubeDisk.boundary q} :=
        (CubeDisk.isClosed_boundary q).preimage continuous_fst
      have c₁ : IsClosed {p : Q × Poly χ' | ∃ i, size p.2 i = 1} :=
        (isClosed_polySphere χ').preimage continuous_snd
      have h1 : ContinuousOn f₂ {p : Q × Poly χ' | p.1 ∈ CubeDisk.boundary q} := by
        refine ContinuousOn.congr ?_ hf₂'
        exact hf.comp (by fun_prop : Continuous fun p : Q × Poly χ' =>
          ((p.1, J₁ p.2) : Q × PolySphere χ)).continuousOn fun p hp => hp
      have h2 : ContinuousOn f₂ {p : Q × Poly χ' | ∃ i, size p.2 i = 1} := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.congr (f := fun p : {p : Q × Poly χ' | ∃ i, size p.2 i = 1} =>
          F₁ (1, p.1.1, ⟨p.1.2, p.2⟩)) ?_ fun p => (hf₂ p.1 p.2).symm
        refine F₁.continuous.comp (continuous_const.prodMk (Continuous.prodMk (by fun_prop) ?_))
        exact Continuous.subtype_mk (by fun_prop) _
      exact h1.union_of_isClosed h2 c₀ c₁) (by
      rintro h hh p hp
      rcases hp with hp | hp
      · rw [hf₂' p hp, hf₂' (h • p) hp, ← hfT h trivial (p.1, J₁ p.2) hp]
        exact congrArg f (Prod.ext rfl (hJ₁ h _ hh))
      · have hp' : ∃ i, size (h • p).2 i = 1 := hp.imp fun i hi => (size_smul h _ i).trans hi
        rw [hf₂ p hp, hf₂ _ hp']
        exact hF₁K h hh (1, p.1, ⟨p.2, hp⟩))
    -- the fundamental set
    let C := FundamentalSet q χ'
    have cC₀ : IsClosed {c : I × Q × Poly χ' | ∃ i, size c.2.2 i = 1} :=
      (isClosed_polySphere χ').preimage (continuous_snd.comp continuous_snd)
    have cC₁ : IsClosed {c : I × Q × Poly χ' | c.1 = 1} :=
      isClosed_singleton.preimage continuous_fst
    have : CompactSpace C := isCompact_iff_compactSpace.mp (cC₁.union cC₀).isCompact
    obtain ⟨G, hG₁, hG₂⟩ := exists_glue (Z := FundamentalSet q χ')
      (A := {c | ∃ i, size c.1.2.2 i = 1})
      (B := {c | c.1.1 = 1}) (cC₀.preimage continuous_subtype_val)
      (cC₁.preimage continuous_subtype_val) (fun c => c.2.symm)
      ⟨fun c => F₁ (c.1.1.1, c.1.1.2.1, ⟨c.1.1.2.2, c.2⟩), F₁.continuous.comp
        ((by fun_prop : Continuous fun c : {c : FundamentalSet q χ' // ∃ i, size c.1.2.2 i = 1} =>
          c.1.1.1).prodMk
          (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)))⟩
      ⟨fun c => F₂ (c.1.1.2.1, c.1.1.2.2), F₂.continuous.comp (by fun_prop)⟩ (by
        rintro ⟨⟨r, u, w⟩, hc⟩ h (rfl : r = 1)
        exact ((hF₂f (u, w) (.inr h)).trans (hf₂ (u, w) h)).symm)
    let c : C(FundamentalSet q χ', Q × PolySphere χ) :=
      ⟨fun c => (c.1.2.1, ⟨j c.1.1 c.1.2.2, (hjm _ _).mpr c.2⟩), by
      refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
      exact hj.comp (by fun_prop : Continuous fun c : FundamentalSet q χ' => (c.1.1, c.1.2.2))⟩
    have hcs (z : Q × PolySphere χ) : ∃ (g : T) (x : C), g • c x = z := by
      obtain ⟨a, r, h⟩ := exists_polar (z.2.1 0)
      obtain ⟨g, rfl⟩ := hχ 0 a
      have hz : g • j r (g⁻¹ • fun i => z.2.1 i.succ) = z.2.1 := by
        refine funext fun i => Fin.cases h.symm (fun i => ?_) i
        exact congrFun (smul_inv_smul g fun i : Fin m => z.2.1 i.succ) i
      refine ⟨g, ⟨(r, z.1, g⁻¹ • fun i => z.2.1 i.succ), (hjm _ _).mp ?_⟩,
        Prod.ext rfl (Subtype.ext hz)⟩
      obtain ⟨i, hi⟩ := z.2.2
      refine ⟨i, ?_⟩
      rw [← hz, size_smul] at hi
      exact hi
    have hGK (h : T) (hh : h ∈ K) (r : I) (u : Q) (w : Poly χ') (hc) (hc') :
        G ⟨(r, u, h • w), hc'⟩ = h • G ⟨(r, u, w), hc⟩ := by
      rcases hc with (rfl : r = 1) | hc
      · rw [hG₂ ⟨(1, u, h • w), hc'⟩ rfl, hG₂ ⟨(1, u, w), _⟩ rfl]
        exact hF₂ h hh (u, w)
      · have hc'' : ∃ i, size (h • w) i = 1 := hc.imp fun i hi => (size_smul h _ i).trans hi
        rw [hG₁ ⟨(r, u, h • w), hc'⟩ hc'', hG₁ ⟨(r, u, w), _⟩ hc]
        exact hF₁K h hh (r, u, ⟨w, hc⟩)
    obtain ⟨F, hF, hFG⟩ := exists_spread (G := T) c hcs G (by
      rintro a a' ⟨⟨r, u, w⟩, hx⟩ ⟨⟨r', u', w'⟩, hx'⟩ h
      obtain rfl : u = u' := congrArg Prod.fst h
      have h1 : a • j r w = a' • j r' w' := congrArg (fun p => p.2.1) h
      obtain ⟨rfl, h2⟩ := rot_ray_inj (congrFun h1 0 :
        rot (χ 0 a) (ray r) = rot (χ 0 a') (ray r'))
      have h3 : a • w = a' • w' := funext fun i => congrFun h1 i.succ
      by_cases hr : r = 0
      · subst hr
        have hw := hx.resolve_left (zero_ne_one (α := I))
        have hw' := hx'.resolve_left (zero_ne_one (α := I))
        rw [hG₁ ⟨(0, u, w), hx⟩ hw, hG₁ ⟨(0, u, w'), hx'⟩ hw']
        let v : PolySphere χ' := ⟨w, hw⟩
        let v' : PolySphere χ' := ⟨w', hw'⟩
        change a • F₁ (0, u, v) = a' • F₁ (0, u, v')
        rw [hF₁₀, hF₁₀, ← hF₀ a trivial (u, v), ← hF₀ a' trivial (u, v')]
        exact congrArg F₀ (Prod.ext rfl (Subtype.ext h3))
      · have hk : a'⁻¹ * a ∈ K := by
          change χ 0 (a'⁻¹ * a) = 1
          rw [map_mul, map_inv, h2 hr, inv_mul_cancel]
        obtain rfl : w' = (a'⁻¹ * a) • w := by rw [mul_smul, h3, inv_smul_smul]
        rw [hGK _ hk r u w hx hx', ← mul_smul, mul_inv_cancel_left])
    refine ⟨F, fun g _ => hF g, fun z hz => ?_⟩
    obtain ⟨a, ⟨⟨r, u, w⟩, hx⟩, rfl⟩ := hcs z
    have hu : u ∈ CubeDisk.boundary q := hz
    rw [hF, hFG, hfT a trivial _ hu]
    congr 1
    rcases hx with (rfl : r = 1) | hx
    · rw [hG₂ ⟨(1, u, w), _⟩ rfl]
      exact (hF₂f (u, w) (.inl hu)).trans (hf₂' (u, w) hu)
    · rw [hG₁ ⟨(r, u, w), _⟩ hx]
      exact hF₁f r u hu ⟨w, hx⟩

end TopComb.TorusRep
