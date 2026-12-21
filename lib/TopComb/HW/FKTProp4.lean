module

public import TopComb.HW.FKTProp4Model
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.Glue

@[expose] public section

/-!
# Step B of Weber's theorem: Prop. 4, the reflection trick (W5)

Weber's Prop. 4 ([We67, §4]). Let
`Sᵈ` be a PL `d`-sphere, `Sᵃ, Sᵇ ⊆ Sᵈ` PL spheres and `Bᵈ ⊆ Sᵈ` a PL `d`-ball meeting `Sᵃ` and
`Sᵇ` in proper balls `Bᵃ`, `Bᵇ`, with `Sᵃ ∩ Sᵇ` in the interior of `Bᵈ` and `d − 3 ≥ max (a, b)`.
Then:

* (i) a PL self-homeomorphism `h` of `Bᵈ`, the identity on `∂Bᵈ`, gives `h(Bᵃ) ∩ Bᵇ = ∅`; so
  `S*ᵃ = (Sᵃ − Bᵃ) ∪ h(Bᵃ)` misses `Sᵇ`;
* (ii) `S*ᵃ` and `Sᵇ` bound disjoint proper balls in a ball `Bᵈ⁺¹` with boundary `Sᵈ`. We state
  the form used in Lemma 6: for **every** PL `(d+1)`-ball `J` with `∂J = Sᵈ` and every proper
  `(b+1)`-ball `Dᵇ` of `J` with `∂Dᵇ = Sᵇ`, the sphere `S*ᵃ` bounds a proper `(a+1)`-ball of `J`
  disjoint from `Dᵇ`.

`weberProp4` is proved by Weber's argument: `Bᵈ` and its complement `B'ᵈ = cl(Sᵈ − Bᵈ)`
(`BallComplementStmt`) meet `Sᵇ` in standard pairs (Zeeman's unknotting, `unknotBallStmt_all'`),
which glue to a PL homeomorphism from the model `crossSphere (d+1)` carrying `Bᵈ` to the upper
hemisphere and `Sᵇ` to the standard sphere (`IsStdBallPair.exists_glue`); the model statements are
`exists_relMove_model` and `exists_disjoint_balls_model` (`HW/FKTProp4Model.lean`).

Difference from the printed statement: Weber's ambient isotopy of `Bᵈ` fixed on `Sᵈ⁻¹` is given
by its end map, a PL self-homeomorphism of `Bᵈ` fixing `∂Bᵈ` (isotopic to the identity rel `∂` by
the Alexander trick); and `a ≥ 1` is assumed (for `a = 0`, `Sᵃ` is two points). The remark "in
particular the linking coefficients vanish" is not formalized. These readings are confirmed by
the author.
-/

noncomputable section

open Set TauCeti

namespace TopComb.HW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ### PL homeomorphisms by ambient maps -/

/-- `f : X → Y` is a PL homeomorphism with PL inverse `f'` (as ambient maps). -/
structure IsPLHomeoPair (X : Set E) (Y : Set F) (f : E → F) (f' : F → E) : Prop where
  pl : TauCeti.IsPLOn f X
  pl' : TauCeti.IsPLOn f' Y
  maps : MapsTo f X Y
  maps' : MapsTo f' Y X
  inv : LeftInvOn f' f X
  inv' : LeftInvOn f f' Y

namespace IsPLHomeoPair

variable {X : Set E} {Y : Set F} {f : E → F} {f' : F → E}

/-- The `PLEquiv`. -/
def toPLEquiv (h : IsPLHomeoPair X Y f f') : PLEquiv X Y :=
  PLEquiv.ofInverse f f' h.pl h.pl' h.maps h.maps' h.inv h.inv'

theorem toPLEquiv_apply (h : IsPLHomeoPair X Y f f') (x : X) :
    (h.toPLEquiv.toHomeomorph x : F) = f x := rfl

theorem symm (h : IsPLHomeoPair X Y f f') : IsPLHomeoPair Y X f' f :=
  ⟨h.pl', h.pl, h.maps', h.maps, h.inv', h.inv⟩

theorem injOn (h : IsPLHomeoPair X Y f f') : InjOn f X := h.inv.injOn

theorem image_eq (h : IsPLHomeoPair X Y f f') : f '' X = Y :=
  (h.maps.image_subset).antisymm fun y hy => ⟨f' y, h.maps' hy, h.inv' hy⟩

/-- Restriction to a subset carried onto a subset. -/
theorem restrict (h : IsPLHomeoPair X Y f f') {A : Set E} {B : Set F} (hA : A ⊆ X)
    (hB : B ⊆ Y) (hAB : ∀ x ∈ X, f x ∈ B ↔ x ∈ A) : IsPLHomeoPair A B f f' := by
  refine ⟨h.pl.mono hA, h.pl'.mono hB, fun x hx => (hAB x (hA hx)).2 hx, fun y hy => ?_,
    h.inv.mono hA, h.inv'.mono hB⟩
  rw [← hAB _ (h.maps' (hB hy)), h.inv' (hB hy)]
  exact hy

/-- The image of a subset. -/
theorem restrict_image (h : IsPLHomeoPair X Y f f') {A : Set E} (hA : A ⊆ X) :
    IsPLHomeoPair A (f '' A) f f' :=
  h.restrict hA (h.maps.mono_left hA).image_subset fun x hx => ⟨fun ⟨y, hy, hxy⟩ => by
    rw [← h.inv hx, ← hxy, h.inv (hA hy)]; exact hy, fun hx' => ⟨x, hx', rfl⟩⟩

/-- Composition. -/
theorem comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Z : Set G} {g : F → G}
    {g' : G → F} (hg : IsPLHomeoPair Y Z g g') (h : IsPLHomeoPair X Y f f') :
    IsPLHomeoPair X Z (g ∘ f) (f' ∘ g') :=
  ⟨hg.pl.comp h.pl h.maps, h.pl'.comp hg.pl' hg.maps', hg.maps.comp h.maps,
    h.maps'.comp hg.maps', fun x hx => by
      simp only [Function.comp_apply]; rw [hg.inv (h.maps hx), h.inv hx],
    fun z hz => by simp only [Function.comp_apply]; rw [h.inv' (hg.maps' hz), hg.inv' hz]⟩

/-- The boundary of a ball is carried to the boundary. -/
theorem plBoundary_image (h : IsPLHomeoPair X Y f f') {n : ℕ} (hX : IsPLBallE n X) :
    plBoundary n Y = f '' plBoundary n X := by
  rw [h.toPLEquiv.plBoundary_target hX]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, plBoundary_subset _ _ hx⟩, hx, rfl⟩

theorem isPLBall (h : IsPLHomeoPair X Y f f') {n : ℕ} (hX : IsPLBallE n X) : IsPLBallE n Y :=
  hX.of_plEquiv h.toPLEquiv

/-- Proper ball pairs are carried to proper ball pairs. -/
theorem isProperBallPair_image (h : IsPLHomeoPair X Y f f') {q n : ℕ} {D : Set E}
    (hD : IsProperBallPair q n X D) :
    IsProperBallPair q n Y (f '' D) ∧ plBoundary n (f '' D) = f '' plBoundary n D := by
  have hDX := hD.1.2.2
  have hmp : h.toPLEquiv.MapsPair D (f '' D) := fun x => by
    show f x ∈ f '' D ↔ (x : E) ∈ D
    exact ⟨fun ⟨y, hy, hxy⟩ => h.injOn (hDX hy) x.2 hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hsub : f '' D ⊆ Y := (h.maps.mono_left hDX).image_subset
  exact ⟨hD.of_pairPLHomeomorphic hsub ⟨h.toPLEquiv, hmp⟩,
    (h.restrict_image hDX).plBoundary_image hD.1.2.1⟩

end IsPLHomeoPair

theorem exists_homeoPair_of_plEquiv {X : Set E} {Y : Set F} (e : PLEquiv X Y) :
    ∃ f f', IsPLHomeoPair X Y f f' ∧ ∀ x : X, f x = (e.toHomeomorph x : F) := by
  obtain ⟨f, f', hf, hf', hfe, hf'e⟩ := e.exists_maps
  refine ⟨f, f', ⟨hf, hf', fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩, hfe⟩
  · rw [hfe ⟨x, hx⟩]; exact Subtype.coe_prop _
  · rw [hf'e ⟨y, hy⟩]; exact Subtype.coe_prop _
  · rw [hfe ⟨x, hx⟩, hf'e, Homeomorph.symm_apply_apply]
  · rw [hf'e ⟨y, hy⟩, hfe, Homeomorph.apply_symm_apply]

/-! ### Complements in spheres -/

section Compl

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem closure_diff_subset_of_isClosed {S B : Set E} (hS : IsClosed S) :
    closure (S \ B) ⊆ S :=
  closure_minimal sdiff_subset hS

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The two halves of a sphere cut by a ball. -/
theorem union_closure_diff {S B : Set E} (hS : IsClosed S) (hBS : B ⊆ S) :
    B ∪ closure (S \ B) = S := by
  refine (union_subset hBS (closure_diff_subset_of_isClosed hS)).antisymm fun x hx => ?_
  by_cases hxB : x ∈ B
  · exact Or.inl hxB
  · exact Or.inr (subset_closure ⟨hx, hxB⟩)

/-- **The complementary pair.** If the ball `Bᵈ` of the sphere `Sᵈ` meets the sphere `Sᵃ ⊆ Sᵈ` in
a proper ball `Bᵃ`, then `B'ᵈ = cl(Sᵈ − Bᵈ)` meets `Sᵃ` in the proper ball `B'ᵃ = cl(Sᵃ − Bᵃ)`,
with `∂B'ᵃ = ∂Bᵃ`. -/
theorem isProperBallPair_compl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d a : ℕ} {Sd Bd Sa : Set E} (hSd : IsPLSphere d Sd)
    (hBd : IsPLBallE d Bd) (hBdSd : Bd ⊆ Sd) (hSa : IsPLSphere a Sa) (hSaSd : Sa ⊆ Sd)
    (h1 : IsProperBallPair d a Bd (Bd ∩ Sa)) :
    IsProperBallPair d a (closure (Sd \ Bd)) (closure (Sd \ Bd) ∩ Sa) ∧
      plBoundary a (closure (Sd \ Bd) ∩ Sa) = plBoundary a (Bd ∩ Sa) ∧
      closure (Sd \ Bd) ∩ Sa = closure (Sa \ (Bd ∩ Sa)) := by
  obtain ⟨hB'd, hB'db, hB'dI⟩ := UKCollar.ballComplementStmt d E Sd Bd hSd hBd hBdSd
  have hBa := h1.1.2.1
  have hBaSa : Bd ∩ Sa ⊆ Sa := inter_subset_right
  obtain ⟨hB'a, hB'ab, hB'aI⟩ := UKCollar.ballComplementStmt a E Sa (Bd ∩ Sa) hSa hBa hBaSa
  have hSac : IsClosed Sa := (TopComb.IsPLSphere.isCompact hSa).isClosed
  have hSdc : IsClosed Sd := (TopComb.IsPLSphere.isCompact hSd).isClosed
  -- the complementary ball of `Sᵃ` is the trace of `B'ᵈ`
  have heq : closure (Sd \ Bd) ∩ Sa = closure (Sa \ (Bd ∩ Sa)) := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxa⟩
      by_cases hxB : x ∈ Bd
      · have hxb : x ∈ plBoundary d Bd := by rw [← hB'dI]; exact ⟨hx, hxB⟩
        have hxba : x ∈ plBoundary a (Bd ∩ Sa) := by rw [← h1.2]; exact ⟨⟨hxB, hxa⟩, hxb⟩
        rw [← hB'aI] at hxba
        exact hxba.1
      · exact subset_closure ⟨hxa, fun h => hxB h.1⟩
    · refine subset_inter ?_ (closure_diff_subset_of_isClosed hSac)
      refine closure_mono fun x hx => ⟨hSaSd hx.1, fun h => hx.2 ⟨h, hx.1⟩⟩
  refine ⟨⟨⟨hB'd, heq ▸ hB'a, inter_subset_left⟩, ?_⟩, by rw [heq, hB'ab], heq⟩
  rw [hB'db, heq, hB'ab]
  apply Subset.antisymm
  · rintro x ⟨hx, hxb⟩
    have hxa : x ∈ Sa := closure_diff_subset_of_isClosed hSac hx
    have hxB : x ∈ Bd := plBoundary_subset _ _ hxb
    rw [← h1.2]; exact ⟨⟨hxB, hxa⟩, hxb⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [← hB'aI] at hx; exact hx.1
    · rw [← h1.2] at hx; exact hx.2

end Compl

/-! ### Prop. 4 -/

/-- **Weber's Prop. 4** (the reflection trick, [We67, §4]). Let `Sᵈ` be a PL `d`-sphere in a
finite-dimensional space, `Sᵃ, Sᵇ ⊆ Sᵈ` PL spheres (`a ≥ 1`, `a + 3 ≤ d`, `b + 3 ≤ d`), and
`Bᵈ ⊆ Sᵈ` a PL `d`-ball meeting `Sᵃ` and `Sᵇ` in proper balls, with `Sᵃ ∩ Sᵇ` in the interior of
`Bᵈ`. Then a PL self-homeomorphism `H` of `Bᵈ`, the identity on `∂Bᵈ`, gives
* (i) `H(Bᵈ ∩ Sᵃ) ∩ Bᵈ ∩ Sᵇ = ∅`, so `S*ᵃ = (Sᵃ − Bᵈ) ∪ H(Bᵈ ∩ Sᵃ)` misses `Sᵇ`;
* (ii) for every PL `(d+1)`-ball `J` with `∂J = Sᵈ` and every proper `(b+1)`-ball `Dᵇ` of `J`
  with `∂Dᵇ = Sᵇ`, `S*ᵃ` bounds a proper `(a+1)`-ball of `J` disjoint from `Dᵇ`. -/
theorem weberProp4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d a b : ℕ} (ha : 1 ≤ a) (had : a + 3 ≤ d) (hbd : b + 3 ≤ d) {Sd Sa Sb Bd : Set E}
    (hSd : IsPLSphere d Sd) (hBd : IsPLBallE d Bd) (hBdSd : Bd ⊆ Sd) (hSa : IsPLSphere a Sa)
    (hSaSd : Sa ⊆ Sd) (hSb : IsPLSphere b Sb) (hSbSd : Sb ⊆ Sd)
    (h1a : IsProperBallPair d a Bd (Bd ∩ Sa)) (h1b : IsProperBallPair d b Bd (Bd ∩ Sb))
    (h2 : Sa ∩ Sb ⊆ Bd \ plBoundary d Bd) :
    ∃ H H' : E → E, IsPLHomeoPair Bd Bd H H' ∧ (∀ y ∈ plBoundary d Bd, H y = y) ∧
      Disjoint (H '' (Bd ∩ Sa)) (Bd ∩ Sb) ∧ Disjoint ((Sa \ Bd) ∪ H '' (Bd ∩ Sa)) Sb ∧
      ∀ J Db : Set E, IsPLBallE (d + 1) J → plBoundary (d + 1) J = Sd →
        IsProperBallPair (d + 1) (b + 1) J Db → plBoundary (b + 1) Db = Sb →
        ∃ Da : Set E, IsProperBallPair (d + 1) (a + 1) J Da ∧
          plBoundary (a + 1) Da = (Sa \ Bd) ∪ H '' (Bd ∩ Sa) ∧ Disjoint Da Db := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  set B'd := closure (Sd \ Bd)
  obtain ⟨hB'd, hB'db, hB'dI⟩ := UKCollar.ballComplementStmt (m + 1) E Sd Bd hSd hBd hBdSd
  obtain ⟨hpa', hpa'b, hpa'eq⟩ := isProperBallPair_compl hSd hBd hBdSd hSa hSaSd h1a
  obtain ⟨hpb', hpb'b, hpb'eq⟩ := isProperBallPair_compl hSd hBd hBdSd hSb hSbSd h1b
  have hSdc : IsClosed Sd := (TopComb.IsPLSphere.isCompact hSd).isClosed
  have hSbc : IsClosed Sb := (TopComb.IsPLSphere.isCompact hSb).isClosed
  have hSac : IsClosed Sa := (TopComb.IsPLSphere.isCompact hSa).isClosed
  have hUd : Bd ∪ B'd = Sd := union_closure_diff hSdc hBdSd
  -- the gluing homeomorphism from the model sphere
  have hstd₁ := MW.unknotBallStmt_all' b (m + 1) (by omega) E _ _ h1b
  have hstd₂ := MW.unknotBallStmt_all' b (m + 1) (by omega) E _ _ hpb'
  obtain ⟨e, he, heP, heM⟩ := hstd₁.exists_glue hstd₂ (by rw [inter_comm, hB'dI])
    hB'db (by rw [h1b.2, hpb'.2, hpb'b])
  have hUb : Bd ∩ Sb ∪ B'd ∩ Sb = Sb := by
    rw [← union_inter_distrib_right, hUd, inter_eq_right.2 hSbSd]
  obtain ⟨ε, ε', hε, hεe⟩ := exists_homeoPair_of_plEquiv (e.cast rfl hUd)
  have hεe' : ∀ x (hx : x ∈ crossSphere (m + 2)), ε x = (e.toHomeomorph ⟨x, hx⟩ : E) :=
    fun x hx => by rw [hεe ⟨x, hx⟩, PLEquiv.cast_apply]
  -- the pull-backs to the model
  have hεP : ∀ x ∈ crossSphere (m + 2), ε x ∈ Bd ↔ x ∈ hemisphere (m + 1) 1 := fun x hx => by
    rw [hεe' x hx]; exact heP ⟨x, hx⟩
  have hεM : ∀ x ∈ crossSphere (m + 2), ε x ∈ B'd ↔ x ∈ hemisphere (m + 1) (-1) := fun x hx => by
    rw [hεe' x hx]; exact heM ⟨x, hx⟩
  have hεb : ∀ x ∈ crossSphere (m + 2), ε x ∈ Sb ↔ x ∈ coordSub (m + 2) (b + 1) := fun x hx => by
    rw [hεe' x hx]
    have := he ⟨x, hx⟩
    rw [hUb] at this
    exact this
  have hHP : (hemisphere (m + 1) 1) ⊆ crossSphere (m + 2) := inter_subset_left
  have hHM : (hemisphere (m + 1) (-1)) ⊆ crossSphere (m + 2) := inter_subset_left
  have hεP' := hε.restrict hHP (subset_union_left.trans hUd.subset) hεP
  have hεM' := hε.restrict hHM (subset_union_right.trans hUd.subset) hεM
  -- `Bᵃ` and `B'ᵃ` in the model
  set Ba₀ := ε' '' (Bd ∩ Sa)
  set B'a₀ := ε' '' (B'd ∩ Sa)
  obtain ⟨hBa₀, hBa₀b⟩ := hεP'.symm.isProperBallPair_image h1a
  obtain ⟨hB'a₀, hB'a₀b⟩ := hεM'.symm.isProperBallPair_image hpa'
  have hbd₀ : plBoundary (k + 1) Ba₀ = plBoundary (k + 1) B'a₀ := by
    rw [hBa₀b, hB'a₀b, hpa'b]
  -- (i) in the model
  obtain ⟨H₀, H₀', hH₀1, hH₀2, hH₀3, hH₀4, hH₀5, hH₀6, hH₀fix, hH₀img⟩ :=
    exists_relMove_model (by omega) hBa₀ hB'a₀ hbd₀
  have hH₀ : IsPLHomeoPair (hemisphere (m + 1) 1) (hemisphere (m + 1) 1) H₀ H₀' :=
    ⟨hH₀1, hH₀2, hH₀3, hH₀4, hH₀5, hH₀6⟩
  set H := ε ∘ H₀ ∘ ε'
  set H' := ε ∘ H₀' ∘ ε'
  have hH : IsPLHomeoPair Bd Bd H H' := (hεP'.comp hH₀).comp hεP'.symm
  -- the boundary of `Bᵈ` is the image of the equator
  have hbdBd : plBoundary (m + 1) Bd = ε '' equator (m + 1) := by
    rw [hεP'.plBoundary_image (Lemma19.isPLBall_hemisphere (m := m) (by norm_num)),
      Lemma19.plBoundary_hemisphere (by norm_num)]
  have hHfix : ∀ y ∈ plBoundary (m + 1) Bd, H y = y := by
    intro y hy
    rw [hbdBd] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxP : x ∈ hemisphere (m + 1) 1 := equator_subset_hemisphere 1 hx
    simp only [H, Function.comp_apply]
    rw [hεP'.inv hxP, hH₀fix x hx]
  have hHimg : H '' (Bd ∩ Sa) = ε '' (mir '' B'a₀) := by
    rw [← hH₀img]
    simp only [H, Set.image_comp]
  -- the mirror of `B'ᵃ` misses `Sᵇ`
  have hSab : ∀ x ∈ B'd ∩ Sa, x ∉ Sb := by
    rintro x ⟨hx, hxa⟩ hxb
    obtain ⟨hxB, hxnb⟩ := h2 ⟨hxa, hxb⟩
    exact hxnb (hB'dI ▸ ⟨hx, hxB⟩)
  have hmirB : ∀ z ∈ mir '' B'a₀, ε z ∉ Sb := by
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩ hz
    have hyM : ε' x ∈ hemisphere (m + 1) (-1) := hεM'.maps' hx.1
    have hmS : mir (ε' x) ∈ crossSphere (m + 2) := (mir_mem_hemisphere hyM).1
    rw [hεb _ hmS] at hz
    have hy : ε' x ∈ coordSub (m + 2) (b + 1) := by
      simpa using mir_mem_coordSub (by omega) hz
    rw [← hεb _ (hHM hyM), hεM'.inv' hx.1] at hy
    exact hSab x hx hy
  have hdisj1 : Disjoint (H '' (Bd ∩ Sa)) (Bd ∩ Sb) := by
    rw [hHimg, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzb
    exact hmirB z hz hzb.2
  have hHBd : H '' (Bd ∩ Sa) ⊆ Bd := (hH.maps.mono_left inter_subset_left).image_subset
  have hdisj2 : Disjoint ((Sa \ Bd) ∪ H '' (Bd ∩ Sa)) Sb := by
    rw [Set.disjoint_left]
    rintro x (⟨hxa, hxB⟩ | hx) hxb
    · exact hxB (h2 ⟨hxa, hxb⟩).1
    · exact Set.disjoint_left.1 hdisj1 hx ⟨hHBd hx, hxb⟩
  refine ⟨H, H', hH, hHfix, hdisj1, hdisj2, fun J Db hJ hJb hDb hDbb => ?_⟩
  -- (ii): extend the model homeomorphism over `J`
  have hcb : plBoundary (m + 2) (crossBall (m + 2)) = crossSphere (m + 2) := plBoundary_crossBall _
  obtain ⟨Φ, hΦ⟩ := PLEquiv.exists_extend_plBoundary (isPLBall_crossBall (m + 2)) hJ
    ((e.cast rfl hUd).cast hcb.symm hJb.symm)
  obtain ⟨φ, φ', hφ, hφe⟩ := exists_homeoPair_of_plEquiv Φ
  have hφε : ∀ x ∈ crossSphere (m + 2), φ x = ε x := fun x hx => by
    have hx' : x ∈ plBoundary (m + 2) (crossBall (m + 2)) := hcb ▸ hx
    rw [hφe ⟨x, crossSphere_subset_crossBall hx⟩, hΦ x hx', PLEquiv.cast_apply,
      PLEquiv.cast_apply, hεe' x hx]
  -- the ball `Dᵇ` in the model
  set D₀ := φ' '' Db
  obtain ⟨hD₀, hD₀b⟩ := hφ.symm.isProperBallPair_image hDb
  have hφ'ε' : ∀ y ∈ Sd, φ' y = ε' y := fun y hy => by
    have hy' : ε' y ∈ crossSphere (m + 2) := hε.maps' hy
    have h1 : φ (ε' y) = y := by rw [hφε _ hy', hε.inv' hy]
    calc φ' y = φ' (φ (ε' y)) := by rw [h1]
      _ = ε' y := hφ.inv (crossSphere_subset_crossBall hy')
  have hD₀bd : plBoundary (b + 1) D₀ = crossSphere (m + 2) ∩ coordSub (m + 2) (b + 1) := by
    rw [hD₀b, hDbb]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyd := hSbSd hy
      rw [hφ'ε' y hyd]
      refine ⟨hε.maps' hyd, ?_⟩
      rw [← hεb _ (hε.maps' hyd), hε.inv' hyd]; exact hy
    · rintro ⟨hx, hxb⟩
      refine ⟨ε x, (hεb x hx).2 hxb, ?_⟩
      rw [hφ'ε' _ (hε.maps hx), hε.inv hx]
  have hB'a₀b : Disjoint B'a₀ (coordSub (m + 2) (b + 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hy
    rw [← hεb _ (hHM (hεM'.maps' hx.1)), hεM'.inv' hx.1] at hy
    exact hSab x hx hy
  obtain ⟨Da₀, hDa₀, hDa₀b, hDa₀D⟩ := exists_disjoint_balls_model (by omega) hB'a₀ hB'a₀b hD₀ hD₀bd
  obtain ⟨hDa, hDab⟩ := hφ.isProperBallPair_image hDa₀
  refine ⟨φ '' Da₀, hDa, ?_, ?_⟩
  · rw [hDab, hDa₀b, image_union]
    have hS₀ : B'a₀ ∪ mir '' B'a₀ ⊆ crossSphere (m + 2) := by
      refine union_subset (fun x hx => hHM (hB'a₀.1.2.2 hx)) ?_
      rintro _ ⟨x, hx, rfl⟩; exact (mir_mem_hemisphere (hB'a₀.1.2.2 hx)).1
    have hB'dSd : B'd ⊆ Sd := closure_diff_subset_of_isClosed hSdc
    have himg1 : φ '' B'a₀ = B'd ∩ Sa := by
      rw [image_congr fun x hx => hφε x (hS₀ (Or.inl hx))]
      simp only [B'a₀, ← image_comp]
      refine (image_congr fun y hy => ?_).trans (image_id _)
      exact hε.inv' (hB'dSd hy.1)
    have himg2 : φ '' (mir '' B'a₀) = H '' (Bd ∩ Sa) := by
      rw [hHimg]; exact image_congr fun x hx => hφε x (hS₀ (Or.inr hx))
    rw [himg1, himg2, hpa'eq]
    -- `cl(Sᵃ − Bᵃ) ∪ H(Bᵃ) = (Sᵃ − Bᵈ) ∪ H(Bᵃ)`
    ext x
    constructor
    · rintro (hx | hx)
      · by_cases hxB : x ∈ Bd
        · right
          have hxa : x ∈ Sa := closure_diff_subset_of_isClosed hSac hx
          have hx' : x ∈ B'd ∩ Sa := by rw [hpa'eq]; exact hx
          have hxb : x ∈ plBoundary (m + 1) Bd := by
            rw [← hB'dI]
            exact ⟨hx'.1, hxB⟩
          exact ⟨x, ⟨hxB, hxa⟩, hHfix x hxb⟩
        · exact Or.inl ⟨closure_diff_subset_of_isClosed hSac hx, hxB⟩
      · exact Or.inr hx
    · rintro (⟨hxa, hxB⟩ | hx)
      · exact Or.inl (subset_closure ⟨hxa, fun h => hxB h.1⟩)
      · exact Or.inr hx
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxD
    have hx' : x ∈ crossBall (m + 2) := hDa₀.1.2.2 hx
    refine Set.disjoint_left.1 hDa₀D hx ⟨φ x, hxD, ?_⟩
    exact hφ.inv hx'

end TopComb.HW
