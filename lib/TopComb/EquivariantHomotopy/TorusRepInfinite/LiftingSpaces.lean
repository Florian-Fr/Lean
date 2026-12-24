module

public import TopComb.EquivariantHomotopy.TorusRep.JoinMaps
public import TopComb.EquivariantHomotopy.TorusRepInfinite.DiscLifting

/-!
# Spaces with the lifting property and joins with a circle

Let `T` be a compact abelian group. A `T`-space `W` has the *lifting property*
(`TopComb.TorusRep.HasLifting`) if every `T`-map from `W` to the target of an acyclic `T`-map
`q : E → Q` lifts to `E` up to a `T`-homotopy. The `T`-complexes have this property. The
join of a space having the lifting property with the unit circle of a character onto the circle
has it again (`TopComb.TorusRep.HasLifting.join`), although this join, with the coarse
topology, need not be a complex. The proof replaces `q` by the map of the spaces of maps on the
unit disc which are given on the circle.

The lifting property is what is needed for the equivariant theorem of J. H. C. Whitehead (T. tom
Dieck, *Transformation Groups*, II (2.7)); see
`TopComb.EquivariantHomotopy.TorusRepInfinite.Whitehead`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

universe u

variable {T : Type u} [CommGroup T] [TopologicalSpace T]

variable (T) in
/-- **The lifting property** of a `T`-space `W`: every `T`-map from `W` to the target of an acyclic
`T`-map `q : E → Q` lifts to `E` up to a `T`-homotopy. -/
def HasLifting (W : Type u) [TopologicalSpace W] [MulAction T W] : Prop :=
  ∀ (E Q : Type u) [TopologicalSpace E] [TopologicalSpace Q] [MulAction T E] [MulAction T Q]
    [ContinuousSMul T E] [ContinuousSMul T Q] (q : GMap T E Q), IsAcyclicMap (T := T) q.1 →
      ∀ v : GMap T W Q, ∃ F : GMap T W E, IsGHomotopic T v.1 (q.1.comp F.1)


/-! ### Maps on the unit disc -/

section DiscMaps

variable {χ : Fin 1 → T →ₜ* Circle} {E Q : Type u} [TopologicalSpace E] [TopologicalSpace Q]
  [MulAction T E] [MulAction T Q]

/-- The space of maps from the unit disc of the character `χ` to `E` with the given values `s` on
the unit circle. -/
def DiscMaps (s : GMap T (PolySphere χ) E) : Type u :=
  {φ : C(Poly χ, E) // ∀ w : PolySphere χ, φ w.1 = s.1 w}

instance (s : GMap T (PolySphere χ) E) : TopologicalSpace (DiscMaps s) :=
  inferInstanceAs (TopologicalSpace {φ : C(Poly χ, E) // ∀ w : PolySphere χ, φ w.1 = s.1 w})

variable [ContinuousSMul T E] [ContinuousSMul T Q]

/-- The group acts on maps by conjugation. -/
instance (s : GMap T (PolySphere χ) E) : MulAction T (DiscMaps s) where
  smul g φ := ⟨⟨fun z => g • φ.1 (g⁻¹ • z), (φ.1.continuous.comp
    (continuous_const_smul g⁻¹)).const_smul g⟩, fun w => by
      change g • φ.1 (g⁻¹ • w).1 = _
      rw [φ.2, s.2, smul_inv_smul]⟩
  one_smul φ := Subtype.ext (ContinuousMap.ext fun z => by
    change (1 : T) • φ.1 ((1 : T)⁻¹ • z) = φ.1 z
    rw [inv_one, one_smul, one_smul])
  mul_smul g g' φ := Subtype.ext (ContinuousMap.ext fun z => by
    change (g * g') • φ.1 ((g * g')⁻¹ • z) = g • g' • φ.1 (g'⁻¹ • g⁻¹ • z)
    rw [mul_smul, mul_inv, mul_comm g⁻¹, mul_smul])

/-- The group acts on maps by conjugation. -/
theorem DiscMaps.smul_apply (s : GMap T (PolySphere χ) E) (g : T) (φ : DiscMaps s) (z : Poly χ) :
    (g • φ).1 z = g • φ.1 (g⁻¹ • z) := rfl

instance [ContinuousInv T] (s : GMap T (PolySphere χ) E) : ContinuousSMul T (DiscMaps s) := by
  refine ⟨Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _⟩
  change Continuous fun p : (T × DiscMaps s) × Poly χ => p.1.1 • p.1.2.1 (p.1.1⁻¹ • p.2)
  have h1 : Continuous fun p : (T × DiscMaps s) × Poly χ => p.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  exact (continuous_fst.comp continuous_fst).smul (h1.eval
    ((continuous_fst.comp continuous_fst).inv.smul continuous_snd))

/-- Composition with a `T`-map. -/
def DiscMaps.post (q : GMap T E Q) (s : GMap T (PolySphere χ) E) :
    GMap T (DiscMaps s) (DiscMaps (q.comp s)) :=
  ⟨⟨fun φ => ⟨q.1.comp φ.1, fun w => congrArg q.1 (φ.2 w)⟩,
    ((ContinuousMap.continuous_postcomp q.1).comp continuous_subtype_val).subtype_mk _⟩,
    fun g _ => Subtype.ext (ContinuousMap.ext fun _ => q.2 g _)⟩

/-- The disc of a character as a polydisc with one factor. -/
def discHomeomorph (χ : Fin 1 → T →ₜ* Circle) : CharDisc (χ 0) ≃ₜ Poly χ where
  toFun z := fun _ => (show Disc from z)
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
  continuous_toFun := continuous_pi fun _ => continuous_id
  continuous_invFun := continuous_apply 0

omit [TopologicalSpace E] [TopologicalSpace Q] [MulAction T E] [MulAction T Q]
  [ContinuousSMul T E] [ContinuousSMul T Q] in
/-- The identification of the disc with the polydisc is equivariant. -/
theorem discHomeomorph_smul (g : T) (z : CharDisc (χ 0)) :
    discHomeomorph χ (g • z) = g • discHomeomorph χ z :=
  funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl

variable [CompactSpace T]

omit [ContinuousSMul T Q] in
/-- Lifting on `Dⁿ × D_χ` with the disc in the form of a polydisc. -/
theorem IsAcyclicMap.lifts_poly {q : C(E, Q)} (hq : ∀ (g : T) y, q (g • y) = g • q y)
    (h : IsAcyclicMap (T := T) q) {H : Subgroup T} (hH : IsClosed (H : Set T))
    (χ : Fin 1 → T →ₜ* Circle) (n : ℕ) :
    Lifts H (Triv (CubeDisk n) × Poly χ) {p | p.1 ∈ CubeDisk.boundary n ∨ ∃ i, size p.2 i = 1} q :=
  (h.lifts_disc hq hH (χ 0) n).congr ((Homeomorph.refl _).prodCongr (discHomeomorph χ))
    (fun g p => Prod.ext rfl (discHomeomorph_smul g p.2)) fun p => or_congr Iff.rfl (by
      rw [Fin.exists_fin_one]
      exact Iff.rfl)

/-- **The map of the spaces of maps on the disc is acyclic.** -/
theorem DiscMaps.isAcyclic_post (q : GMap T E Q) (h : IsAcyclicMap (T := T) q.1)
    (s : GMap T (PolySphere χ) E) : IsAcyclicMap (T := T) (post q s).1 := by
  classical
  -- lifting for a family of maps on the disc
  have key (H : Subgroup T) (hH : IsClosed (H : Set T)) (n : ℕ)
      (v : C(Triv (CubeDisk n), DiscMaps (q.comp s))) (hv : ∀ h ∈ H, ∀ x, h • v x = v x)
      (f : CubeDisk.boundary n → DiscMaps s) (hf : Continuous f)
      (hfH : ∀ h ∈ H, ∀ x, h • f x = f x) (hfv : ∀ x, (post q s).1 (f x) = v x.1) :
      ∃ F : C(Triv (CubeDisk n), DiscMaps s), (∀ h ∈ H, ∀ x, h • F x = F x) ∧
        (∀ x : CubeDisk.boundary n, F x.1 = f x) ∧ ∀ x, (post q s).1 (F x) = v x := by
    have hvc : Continuous fun p : Triv (CubeDisk n) × Poly χ => (v p.1).1 p.2 :=
      (continuous_subtype_val.comp (v.continuous.comp continuous_fst)).eval continuous_snd
    let A : Set (Triv (CubeDisk n) × Poly χ) := {p | p.1 ∈ CubeDisk.boundary n}
    let B : Set (Triv (CubeDisk n) × Poly χ) := {p | ∃ i, size p.2 i = 1}
    have hA : IsClosed A := (CubeDisk.isClosed_boundary n).preimage continuous_fst
    have hB : IsClosed B := (isClosed_polySphere χ).preimage continuous_snd
    obtain ⟨e₀⟩ : Nonempty E := by
      let z : Poly χ := fun _ => zero
      obtain ⟨x, -, -⟩ := h.surjective H hH ((v (CubeDisk.center n)).1 z) (by
          rintro ⟨g, hg⟩
          have h3 := congrArg (fun φ => φ.1 z) (hv g hg (CubeDisk.center n))
          have h4 : g⁻¹ • z = z := funext fun _ => rot_zero _
          refine Eq.trans ?_ h3
          change g • (v _).1 z = g • (v _).1 (g⁻¹ • z)
          rw [h4])
      exact ⟨x⟩
    let f' : Triv (CubeDisk n) × Poly χ → E := fun p =>
      if hp : p.1 ∈ CubeDisk.boundary n then (f ⟨p.1, hp⟩).1 p.2 else
      if hp : ∃ i, size p.2 i = 1 then s.1 ⟨p.2, hp⟩ else e₀
    have h₁ (p : Triv (CubeDisk n) × Poly χ) (hp : p.1 ∈ CubeDisk.boundary n) :
        f' p = (f ⟨p.1, hp⟩).1 p.2 := dite_eq_left hp
    have h₂ (p : Triv (CubeDisk n) × Poly χ) (hp : ∃ i, size p.2 i = 1) :
        f' p = s.1 ⟨p.2, hp⟩ := by
      by_cases h' : p.1 ∈ CubeDisk.boundary n
      · rw [h₁ p h']
        exact (f ⟨p.1, h'⟩).2 ⟨p.2, hp⟩
      · exact (dite_eq_right h').trans (dite_eq_left hp)
    have hfc : ContinuousOn f' (A ∪ B) := by
      refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB <;>
        rw [continuousOn_iff_continuous_domRestrict]
      · refine Continuous.congr (f := fun p : A => (f ⟨p.1.1, p.2⟩).1 p.1.2) ?_
          fun p => (h₁ p.1 p.2).symm
        have c₀ : Continuous fun p : A => p.1 := continuous_subtype_val
        have c₁ : Continuous fun p : A => (⟨p.1.1, p.2⟩ : CubeDisk.boundary n) :=
          Continuous.subtype_mk (continuous_fst.comp c₀) _
        have c₂ : Continuous fun p : A => (f ⟨p.1.1, p.2⟩).1 :=
          continuous_subtype_val.comp (hf.comp c₁)
        exact c₂.eval (continuous_snd.comp c₀)
      · refine Continuous.congr (f := fun p : B => s.1 ⟨p.1.2, p.2⟩) ?_ fun p => (h₂ p.1 p.2).symm
        exact s.1.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    obtain ⟨F, hF, hFf, hFv⟩ := h.lifts_poly q.2 hH χ n ⟨fun p => (v p.1).1 p.2, hvc⟩ f' (by
        intro g hg p
        change (v p.1).1 (g • p.2) = g • (v p.1).1 p.2
        have h3 := congrArg (fun φ => φ.1 (g • p.2)) (hv g hg p.1)
        rw [← h3]
        change g • (v p.1).1 (g⁻¹ • g • p.2) = _
        rw [inv_smul_smul]) hfc (by
        rintro g hg p (hp | hp)
        · rw [h₁ p hp, h₁ (g • p) hp]
          have h3 := congrArg (fun φ => φ.1 (g • p.2)) (hfH g hg ⟨p.1, hp⟩)
          refine h3.symm.trans ?_
          change g • (f ⟨p.1, hp⟩).1 (g⁻¹ • g • p.2) = _
          rw [inv_smul_smul]
        · have hp' : ∃ i, size (g • p).2 i = 1 := hp.imp fun i hi => (size_smul g p.2 i).trans hi
          rw [h₂ p hp, h₂ (g • p) hp']
          exact s.2 g ⟨p.2, hp⟩) (by
        rintro p (hp | hp)
        · rw [h₁ p hp]
          exact congrArg (fun φ => φ.1 p.2) (hfv ⟨p.1, hp⟩)
        · rw [h₂ p hp]
          exact ((v p.1).2 ⟨p.2, hp⟩).symm)
    refine ⟨⟨fun x => ⟨⟨fun z => F (x, z), F.continuous.comp (by fun_prop)⟩, fun w => ?_⟩, ?_⟩,
      fun g hg x => ?_, fun x => ?_, fun x => ?_⟩
    · exact (hFf (x, w.1) (.inr w.2)).trans (h₂ _ w.2)
    · exact (F.curry.continuous).subtype_mk _
    · refine Subtype.ext (ContinuousMap.ext fun z => ?_)
      change g • F (x, g⁻¹ • z) = F (x, z)
      rw [← hF g hg]
      exact congrArg F (Prod.ext rfl (smul_inv_smul g z))
    · refine Subtype.ext (ContinuousMap.ext fun z => ?_)
      exact (hFf (x.1, z) (.inl x.2)).trans (h₁ _ x.2)
    · exact Subtype.ext (ContinuousMap.ext fun z => hFv (x, z))
  constructor
  · intro H hH y hy
    have h0 (x : CubeDisk.boundary 0) : False := by
      have := x.2
      simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at this
    obtain ⟨F, hF, -, hFv⟩ := key H hH 0 (ContinuousMap.const _ y) (fun h hh _ => hy ⟨h, hh⟩)
      (fun x => (h0 x).elim) (continuous_iff_continuousAt.mpr fun x => (h0 x).elim)
      (fun _ _ x => (h0 x).elim) fun x => (h0 x).elim
    exact ⟨F (CubeDisk.center 0), fun g => hF g g.2 _, hFv _⟩
  · intro H hH n v f hv hf hfH hfv
    obtain ⟨F, hF, hFf, hFv⟩ := key H hH n v (fun h hh x => (hv h hh x).symm) (fun x => f x.1)
      (continuousOn_iff_continuous_domRestrict.mp hf) (fun h hh x => (hfH h hh x.1 x.2).symm)
      fun x => hfv x.1 x.2
    exact ⟨F, fun h hh x => (hF h hh x).symm, fun x hx => hFf ⟨x, hx⟩, hFv⟩

end DiscMaps

end TopComb.TorusRep
