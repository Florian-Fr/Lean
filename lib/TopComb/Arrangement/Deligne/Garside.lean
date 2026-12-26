module

public import TopComb.Arrangement.Deligne.GalleryMetric

/-!
# Divisibility in the category of positive galleries

Let `R` be a set with a metric `d : R → R → ℕ` that has *local joins*: if `X` and `Y` are adjacent
to `F` and lie between `Z` and `F`, then there is a point `H` between `Z` and `F` such that `X` and
`Y` lie between `H` and `F`, and such that `F` lies between `H` and `W` whenever it lies between `X`
and `W` and between `Y` and `W`. The regions of a simplicial arrangement of hyperplanes have this
property, where `H` is the region opposite to `F` at the common face of codimension two of `F`, `X`
and `Y`.

Under this hypothesis the category of positive galleries has the divisibility properties of a
Garside structure.

## Main results

* `Gallery.exists_of_comp_geod_eq`: if `g ≫ geod X C = g' ≫ geod Y C` for points `X` and `Y`
  adjacent to `C`, then `g = u ≫ geod H X` and `g' = u ≫ geod H Y` for a local join `H`.
* `Gallery.cancel_right`: **morphisms can be cancelled on the right.**
* `Gallery.exists_greatest_endsWith`: for every morphism `h` to `Y` there is a point `G` such that
  `h` ends with `geod E Y` if and only if `E` lies between `G` and `Y`.

The proof of the first statement is an induction on the weight; an induction step for a chain of
exchanges uses that the points `E` such that a morphism of smaller weight ends with `geod E Y` form
a directed set.

## References

* P. Deligne, *Les immeubles des groupes de tresses généralisés*, Invent. Math. 17 (1972), 273–302.
* L. Paris, *Universal cover of Salvetti's complex and topology of simplicial arrangements of
  hyperplanes*, Trans. Amer. Math. Soc. 340 (1993), 149–178.
* E. Brieskorn, K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245–271.
-/

@[expose] public section

open CategoryTheory

namespace TopComb.Gallery

variable {R : Type*} [GalleryMetric R] {A B C D E F G H X Y Z : R}

/-- The property that points adjacent to `F` have local joins. -/
class HasLocalJoins (R : Type*) [GalleryMetric R] : Prop where
  exists_join : ∀ {F Z X Y : R}, Adj X F → Adj Y F → Btw Z X F → Btw Z Y F →
    ∃ H, Btw Z H F ∧ Btw H X F ∧ Btw H Y F ∧ ∀ W, Btw X F W → Btw Y F W → Btw H F W

/-- The morphism `h` ends with the minimal galleries from `E`. -/
def EndsWith (h : pt A ⟶ pt C) (E : R) : Prop := ∃ u : pt A ⟶ pt E, h = u ≫ geod E C

theorem endsWith_self (h : pt A ⟶ pt C) : EndsWith h C := ⟨h, by simp⟩

theorem EndsWith.of_btw {h : pt A ⟶ pt C} (hE : EndsWith h E) (hF : Btw E F C) : EndsWith h F := by
  obtain ⟨u, rfl⟩ := hE
  exact ⟨u ≫ geod E F, by rw [Category.assoc, geod_comp_geod hF]⟩

theorem EndsWith.d_le {h : pt A ⟶ pt C} (hE : EndsWith h E) : d E C ≤ weight h := by
  obtain ⟨u, rfl⟩ := hE
  simp

/-- The statement of the main lemma for morphisms of weight `n`. -/
private def KeyAt (R : Type*) [GalleryMetric R] (n : ℕ) : Prop :=
  ∀ ⦃A X Y C : R⦄ (g : pt A ⟶ pt X) (g' : pt A ⟶ pt Y), Adj X C → Adj Y C →
    weight g + d X C = n → g ≫ geod X C = g' ≫ geod Y C →
      ∃ (G : R) (u : pt A ⟶ pt G), Btw G X C ∧ Btw G Y C ∧ g = u ≫ geod G X ∧ g' = u ≫ geod G Y

variable [HasLocalJoins R]

private theorem KeyAt.exists_join {n : ℕ} (hn : KeyAt R n) {g : pt A ⟶ pt X} {g' : pt A ⟶ pt Y}
    (hX : Adj X C) (hY : Adj Y C) (hw : weight g + d X C = n)
    (h : g ≫ geod X C = g' ≫ geod Y C) :
    ∃ (H : R) (u : pt A ⟶ pt H), Btw H X C ∧ Btw H Y C ∧ g = u ≫ geod H X ∧ g' = u ≫ geod H Y ∧
      ∀ W, Btw X C W → Btw Y C W → Btw H C W := by
  obtain ⟨G, u, h1, h2, rfl, rfl⟩ := hn g g' hX hY hw h
  obtain ⟨H, h3, h4, h5, h6⟩ := HasLocalJoins.exists_join hX hY h1 h2
  exact ⟨H, u ≫ geod G H, h4, h5, by rw [Category.assoc, geod_comp_geod (h3.of_right h4).1],
    by rw [Category.assoc, geod_comp_geod (h3.of_right h5).1], h6⟩

omit [HasLocalJoins R] in
private theorem cancel_aux {N : ℕ} (hN : ∀ n ≤ N, KeyAt R n) {g g' : pt A ⟶ pt X}
    (hw : weight g + d X Y ≤ N) (h : g ≫ geod X Y = g' ≫ geod X Y) : g = g' := by
  induction hn : d X Y using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
    by_cases hXY : X = Y
    · subst hXY
      simpa using h
    · obtain ⟨E, hE, hb⟩ := exists_adj_btw hXY
      have h1 : d X E + d E Y = d X Y := hb
      have h2 := hE.d_pos
      rw [← geod_comp_geod hb, ← Category.assoc, ← Category.assoc] at h
      obtain ⟨G, u, -, -, h3, h4⟩ := hN _ (by rw [weight_comp, weight_geod]; omega) _ _ hE hE rfl h
      exact ih (d X E) (by omega) (by omega) (h3.trans h4.symm) rfl

private theorem directed_aux {N : ℕ} (hN : ∀ n ≤ N, KeyAt R n) {h : pt A ⟶ pt Y}
    (hw : weight h ≤ N) {F G G' : R} (hG : EndsWith h G) (hG' : EndsWith h G')
    (hF : Btw G F Y) (hF' : Btw G' F Y) (hC : Btw G Y C) (hC' : Btw G' Y C) :
    ∃ G'', Btw G'' G Y ∧ Btw G'' G' Y ∧ Btw G'' Y C ∧ EndsWith h G'' := by
  induction hn : weight h - d F Y using Nat.strong_induction_on generalizing F G G' with
  | _ n ih =>
    by_cases h1 : G = F
    · subst h1
      exact ⟨G', hF', .left _ _, hC', hG'⟩
    by_cases h2 : G' = F
    · subst h2
      exact ⟨G, .left _ _, hF, hC, hG⟩
    obtain ⟨X, hX, hX'⟩ := exists_adj_btw h1
    obtain ⟨Z, hZ, hZ'⟩ := exists_adj_btw h2
    have hXF := hF.of_left hX'
    have hZF := hF'.of_left hZ'
    obtain ⟨u, hu⟩ := hG.of_btw hXF.1
    obtain ⟨v, hv⟩ := hG'.of_btw hZF.1
    have hle := (hG.of_btw hXF.1).d_le
    have hle' := (hG'.of_btw hZF.1).d_le
    have e1 : d X F + d F Y = d X Y := hXF.2
    have e2 : d Z F + d F Y = d Z Y := hZF.2
    have p1 := hX.d_pos
    have p2 := hZ.d_pos
    have hwu : weight h = weight u + d X Y := by rw [hu, weight_comp, weight_geod]
    have huv : u ≫ geod X F = v ≫ geod Z F := by
      refine cancel_aux hN (Y := Y) ?_ ?_
      · rw [weight_comp, weight_geod]
        omega
      · rw [Category.assoc, Category.assoc, geod_comp_geod hXF.2, geod_comp_geod hZF.2, ← hu, ← hv]
    obtain ⟨H, t, h3, h4, h5, h6, h7⟩ := (hN _ (by omega)).exists_join hX hZ rfl huv
    -- the local join at `F` is a common upper bound of the points `X` and `Z`
    have hXC : Btw X F C := by
      have a1 := (hC.of_left hXF.1).2
      exact (a1.of_left hXF.2).1
    have hZC : Btw Z F C := by
      have a1 := (hC'.of_left hZF.1).2
      exact (a1.of_left hZF.2).1
    have hFC : Btw F Y C := ((hC.of_left hF).2)
    have hHF : Btw H F C := h7 C hXC hZC
    have hHY := hHF.of_right hFC
    have hHe : EndsWith h H := ⟨t, by
      rw [hu, h5, Category.assoc, geod_comp_geod]
      exact (hHY.1.of_left h3).1⟩
    have hHX : Btw H X Y := (hHY.1.of_left h3).1
    have hHZ : Btw H Z Y := (hHY.1.of_left h4).1
    obtain ⟨G₁, a1, a2, a3, a4⟩ := ih (weight h - d X Y) (by omega) hG hHe hXF.1 hHX hC hHY.2 rfl
    obtain ⟨G₂, b1, b2, b3, b4⟩ := ih (weight h - d Z Y) (by omega) a4 hG'
      (a2.of_right hHZ).2 hZF.1 a3 hC' rfl
    exact ⟨G₂, (b1.of_right a1).2, b2, b3, b4⟩

private theorem step_trans {n : ℕ} (hN : ∀ m < n, KeyAt R m) {g₁ : pt A ⟶ pt X} {g₂ : pt A ⟶ pt Y}
    {g₃ : pt A ⟶ pt Z} (hY : Adj Y C) (hw : weight g₂ + d Y C = n)
    (h : ∃ (G : R) (u : pt A ⟶ pt G), Btw G X C ∧ Btw G Y C ∧ g₁ = u ≫ geod G X ∧
      g₂ = u ≫ geod G Y)
    (h' : ∃ (G : R) (u : pt A ⟶ pt G), Btw G Y C ∧ Btw G Z C ∧ g₂ = u ≫ geod G Y ∧
      g₃ = u ≫ geod G Z) :
    ∃ (G : R) (u : pt A ⟶ pt G), Btw G X C ∧ Btw G Z C ∧ g₁ = u ≫ geod G X ∧
      g₃ = u ≫ geod G Z := by
  obtain ⟨G, u, h1, h2, h3, h4⟩ := h
  obtain ⟨G', u', h1', h2', h3', h4'⟩ := h'
  have hpos := hY.d_pos
  have hN' : ∀ m ≤ weight g₂, KeyAt R m := fun m hm => hN m (by omega)
  obtain ⟨K, k1, k2, k3, t, ht⟩ := directed_aux hN' le_rfl (F := Y) (C := C) ⟨u, h4⟩ ⟨u', h3'⟩
    (.right _ _) (.right _ _) h2 h1'
  have a1 : u = t ≫ geod K G := by
    refine cancel_aux hN' (Y := Y) ?_ ?_
    · rw [h4, weight_comp, weight_geod]
    · rw [Category.assoc, geod_comp_geod k1, ← h4, ← ht]
  have a2 : u' = t ≫ geod K G' := by
    refine cancel_aux hN' (Y := Y) ?_ ?_
    · rw [h3', weight_comp, weight_geod]
    · rw [Category.assoc, geod_comp_geod k2, ← h3', ← ht]
  have b1 := (k3.of_left k1).1.of_right h1
  have b2 := (k3.of_left k2).1.of_right h2'
  refine ⟨K, t, b1.2, b2.2, ?_, ?_⟩
  · rw [h3, a1, Category.assoc, geod_comp_geod b1.1]
  · rw [h4', a2, Category.assoc, geod_comp_geod b2.1]

omit [HasLocalJoins R] in
private theorem cls_exchange (f : Quiver.Path (V := Graph R) A B)
    {m₁ m₂ : Quiver.Path (V := Graph R) B D}
    (g : Quiver.Path (V := Graph R) D E) (h₁ : pathWeight m₁ = d B D) (h₂ : pathWeight m₂ = d B D) :
    cls (f.comp (m₁.comp g)) = cls (f.comp (m₂.comp g)) := by
  rw [cls_comp, cls_comp, cls_comp, cls_comp, cls_eq_geod h₁, cls_eq_geod h₂]

omit [HasLocalJoins R] in
private theorem cls_comp_of_geodesic (f : Quiver.Path (V := Graph R) A B)
    {m : Quiver.Path (V := Graph R) B D} (h : pathWeight m = d B D) :
    cls (f.comp m) = cls f ≫ geod B D := by
  rw [cls_comp, cls_eq_geod h]

omit [HasLocalJoins R] in
private theorem self_key (C : R) {g g' : pt A ⟶ pt X} (h : g = g') :
    ∃ (G : R) (u : pt A ⟶ pt G), Btw G X C ∧ Btw G X C ∧ g = u ≫ geod G X ∧ g' = u ≫ geod G X :=
  ⟨X, g, .left _ _, .left _ _, by simp, by simp [h]⟩

/-- The relation of the main lemma for two galleries. -/
private def PathKey {A C : Graph R} : Quiver.Path A C → Quiver.Path A C → Prop
  | .nil, .nil => True
  | .cons (b := X) p _, .cons (b := Y) q _ => ∃ (G : R) (u : pt (R := R) A ⟶ pt G),
      Btw (R := R) G X C ∧ Btw (R := R) G Y C ∧ cls (R := R) p = u ≫ geod G X ∧
        cls (R := R) q = u ≫ geod G Y
  | _, _ => False

omit [HasLocalJoins R] in
private theorem PathKey.refl {A C : Graph R} (p : Quiver.Path A C) : PathKey p p := by
  cases p with
  | nil => trivial
  | cons p e => exact self_key (R := R) C (g := cls p) rfl

omit [HasLocalJoins R] in
private theorem PathKey.symm {A C : Graph R} {p q : Quiver.Path A C} (h : PathKey p q) :
    PathKey q p := by
  cases p with
  | nil => cases q with
    | nil => trivial
    | cons q e => exact h.elim
  | cons p e => cases q with
    | nil => exact h.elim
    | cons q e' =>
      obtain ⟨G, u, h1, h2, h3, h4⟩ := h
      exact ⟨G, u, h2, h1, h4, h3⟩

omit [HasLocalJoins R] in
private theorem PathKey.of_compClosure {A C : Graph R} {p q : Quiver.Path A C}
    (h : HomRel.CompClosure (geodesicRel R) (X := A) (Y := C) p q) : PathKey p q := by
  obtain ⟨a, b, f, m₁, m₂, g, h1, h2⟩ := h
  change PathKey (Quiver.Path.comp f (Quiver.Path.comp m₁ g))
    (Quiver.Path.comp f (Quiver.Path.comp m₂ g))
  cases g with
  | cons g e =>
    exact self_key (R := R) C (cls_exchange (R := R) f g h1 h2)
  | nil =>
    cases m₁ with
    | nil => cases m₂ with
      | nil => exact PathKey.refl _
      | cons m₂ e =>
        have h3 := e.down.d_pos
        change pathWeight m₂ + _ = _ at h2
        have h4 := d_self (R := R) C
        omega
    | cons m₁ e => cases m₂ with
      | nil =>
        have h3 := e.down.d_pos
        change pathWeight m₁ + _ = _ at h1
        have h4 := d_self (R := R) C
        omega
      | cons m₂ e' =>
        have key : ∀ {X Y : Graph R} (m : Quiver.Path (V := Graph R) a X) (e : Adj (R := R) X Y),
            pathWeight m + d (R := R) X Y = d (R := R) a Y →
              pathWeight m = d (R := R) a X ∧ Btw (R := R) a X Y := by
          intro X Y m e h
          have h3 := d_le_pathWeight m
          have h4 := d_triangle (R := R) a X Y
          unfold Btw
          omega
        obtain ⟨a1, a2⟩ := key m₁ e.down h1
        obtain ⟨b1, b2⟩ := key m₂ e'.down h2
        exact ⟨a, cls (R := R) f, a2, b2, cls_comp_of_geodesic (R := R) f a1,
          cls_comp_of_geodesic (R := R) f b1⟩

private theorem PathKey.trans {n : ℕ} (hN : ∀ m < n, KeyAt R m) {A C : Graph R}
    {p q r : Quiver.Path A C} (hw : pathWeight q = n) (h : PathKey p q) (h' : PathKey q r) :
    PathKey p r := by
  cases q with
  | nil => cases p with
    | nil => exact h'
    | cons p e => exact h.elim
  | cons q e => cases p with
    | nil => exact h.elim
    | cons p e₁ => cases r with
      | nil => exact h'.elim
      | cons r e₂ => exact step_trans (g₂ := cls q) hN e.down hw h h'

private theorem keyAt (n : ℕ) : KeyAt R n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A X Y C g g' hX hY hw h
    obtain ⟨p, rfl⟩ := cls_surjective g
    obtain ⟨q, rfl⟩ := cls_surjective g'
    rw [← cls_cons p hX, ← cls_cons q hY] at h
    have h1 := Quot.eqvGen_exact h
    suffices H : ∀ {p q : Quiver.Path (V := Graph R) A C}, Relation.EqvGen
        (@HomRel.CompClosure _ _ (geodesicRel R) A C) p q → pathWeight p = n → PathKey p q from
      H h1 hw
    intro p q hpq
    have hwt : ∀ {p q : Quiver.Path (V := Graph R) A C}, Relation.EqvGen
        (@HomRel.CompClosure _ _ (geodesicRel R) A C) p q → pathWeight p = pathWeight q :=
      fun {p q} h => congrArg weight (show cls p = cls q from Quot.eqvGen_sound h)
    induction hpq with
    | rel p q h => exact fun _ => PathKey.of_compClosure h
    | refl p => exact fun _ => PathKey.refl p
    | symm p q h ih' => exact fun hp => (ih' ((hwt h).trans hp)).symm
    | trans p q r h h' ih₁ ih₂ =>
      exact fun hp => (ih₁ hp).trans ih ((hwt h).symm.trans hp) (ih₂ ((hwt h).symm.trans hp))

/-! ### The main results -/

/-- **The main lemma on positive galleries.** If two morphisms that end with a step from `X` to `C`
and with a step from `Y` to `C` are equal, then they have a common beginning, up to a local join `H`
of `X` and `Y`, and continue with minimal galleries. -/
theorem exists_of_comp_geod_eq {g : pt A ⟶ pt X} {g' : pt A ⟶ pt Y} (hX : Adj X C) (hY : Adj Y C)
    (h : g ≫ geod X C = g' ≫ geod Y C) :
    ∃ (H : R) (u : pt A ⟶ pt H), Btw H X C ∧ Btw H Y C ∧ g = u ≫ geod H X ∧ g' = u ≫ geod H Y ∧
      ∀ W, Btw X C W → Btw Y C W → Btw H C W :=
  (keyAt _).exists_join hX hY rfl h

theorem cancel_geod {g g' : pt A ⟶ pt X} (h : g ≫ geod X Y = g' ≫ geod X Y) : g = g' :=
  cancel_aux (fun n _ => keyAt n) le_rfl h

/-- **Positive galleries can be cancelled on the right.** -/
theorem cancel_right {g g' : pt A ⟶ pt X} {f : pt X ⟶ pt Y} (h : g ≫ f = g' ≫ f) : g = g' := by
  induction f using hom_induction with
  | id => simpa using h
  | step D E f hD ih =>
    rw [← Category.assoc, ← Category.assoc] at h
    exact ih (cancel_geod h)

/-- The points `E` such that `h` ends with `geod E Y` form a directed set. -/
theorem EndsWith.directed {h : pt A ⟶ pt Y} (hG : EndsWith h G) (hH : EndsWith h H) :
    ∃ K, Btw K G Y ∧ Btw K H Y ∧ EndsWith h K := by
  obtain ⟨K, h1, h2, -, h3⟩ := directed_aux (fun n _ => keyAt n) le_rfl (F := Y) (C := Y) hG hH
    (.right _ _) (.right _ _) (.right _ _) (.right _ _)
  exact ⟨K, h1, h2, h3⟩

/-- **The greatest minimal end of a positive gallery.** For every morphism `h` to `Y` there is a
point `G` such that `h` ends with `geod E Y` if and only if `E` lies between `G` and `Y`. -/
theorem exists_greatest_endsWith (h : pt A ⟶ pt Y) : ∃ G, ∀ E, EndsWith h E ↔ Btw G E Y := by
  classical
  have hex : ∃ n, ∃ G, EndsWith h G ∧ weight h - d G Y = n := ⟨_, Y, endsWith_self h, rfl⟩
  obtain ⟨G, hG, hn⟩ := Nat.find_spec hex
  refine ⟨G, fun E => ⟨fun hE => ?_, hG.of_btw⟩⟩
  obtain ⟨K, h1, h2, h3⟩ := hG.directed hE
  have h4 := Nat.find_min' hex ⟨K, h3, rfl⟩
  have h5 := h3.d_le
  have h6 := hG.d_le
  have h7 := h1.d_le_right
  rwa [← h1.eq_of_d_le (by omega)]

end TopComb.Gallery
