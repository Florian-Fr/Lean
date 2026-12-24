module

public import TopComb.EquivariantHomotopy.TorusRep.PolydiscExtension
public import TopComb.GCW.Colimit

/-!
# Extending equivariant maps on the product of a space and a complex

Let `X` be a `T`-complex, `P` a compact `T`-space and `E ⊆ P × X` a closed invariant subset. A
`T`-map `E → Y` extends to `P × X` if it can be extended over the cells: for a cell `T/H × D^n`
the problem is the extension of an `H`-map to `D^n × P`. This is the step by step construction
of T. tom Dieck, *Transformation Groups*, II.1, with a second factor on which `T` acts.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb

universe u v

variable {T : Type v} {X : Type u} [CommGroup T] [TopologicalSpace T] [TopologicalSpace X]
  [MulAction T X] [ContinuousSMul T X] {P Y : Type*} [TopologicalSpace P] [LocallyCompactSpace P]
  [MulAction T P] [ContinuousSMul T P] [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y]
  {E : Set (P × X)} {f : P × X → Y} [IsTopologicalGroup T]

open TorusRep

/-- The extension problem on the cell `D^n` with the map `φ : D^n → X`: the map is given on
`∂D^n × P` and on the preimage of `E`. -/
def cellProblem (E : Set (P × X)) {n : ℕ} (φ : C(CubeDisk n, X)) : Set (Triv (CubeDisk n) × P) :=
  {p | p.1 ∈ CubeDisk.boundary n ∨ (p.2, φ p.1) ∈ E}

/-- Extension over attached cells. -/
theorem GCellAttachment.exists_extend_equivariant {A B : Set X} {n : ℕ}
    (c : GCellAttachment.{u, v, u} T A B n) (hA : IsClosed A) (hE : IsClosed E)
    (hEG : ∀ (g : T), ∀ p ∈ E, g • p ∈ E) (hf : ContinuousOn f E)
    (hfG : ∀ (g : T), ∀ p ∈ E, f (g • p) = g • f p) (a : P × X → Y)
    (ha : ContinuousOn a (univ ×ˢ A))
    (haG : ∀ (g : T) w, ∀ x ∈ A, a (g • w, g • x) = g • a (w, x))
    (haf : ∀ w, ∀ x ∈ A, (w, x) ∈ E → a (w, x) = f (w, x))
    (hcell : ∀ j, Extends (c.isotropy j) (Triv (CubeDisk n) × P) (cellProblem E (c.charMap j)) Y) :
    ∃ F : P × X → Y, ContinuousOn F (univ ×ˢ B) ∧
      (∀ (g : T) w, ∀ x ∈ B, F (g • w, g • x) = g • F (w, x)) ∧
      (∀ w, ∀ x ∈ B, (w, x) ∈ E → F (w, x) = f (w, x)) ∧ ∀ w, ∀ x ∈ A, F (w, x) = a (w, x) := by
  classical
  have key (j : c.ι) : ∃ k : C(Triv (CubeDisk n) × P, Y),
      (∀ h ∈ c.isotropy j, ∀ p, k (h • p) = h • k p) ∧
      (∀ (x : CubeDisk n) (w : P), ‖(x : Fin n → ℝ)‖ = 1 → k (x, w) = a (w, c.charMap j x)) ∧
      ∀ (x : CubeDisk n) (w : P), (w, c.charMap j x) ∈ E → k (x, w) = f (w, c.charMap j x) := by
    let φ : Triv (CubeDisk n) × P → P × X := fun p => (p.2, c.charMap j p.1)
    have hφ : Continuous φ := continuous_snd.prodMk ((c.charMap j).continuous.comp continuous_fst)
    have hφG (h : T) (hh : h ∈ c.isotropy j) (p) : φ (h • p) = h • φ p :=
      Prod.ext rfl (c.smul_charMap j h hh p.1).symm
    let b : Triv (CubeDisk n) × P → Y := fun p =>
      if p.1 ∈ CubeDisk.boundary n then a (φ p) else f (φ p)
    have hb₁ (p : Triv (CubeDisk n) × P) (hp : p.1 ∈ CubeDisk.boundary n) : b p = a (φ p) :=
      ite_eq_left hp
    have hb₂ (p : Triv (CubeDisk n) × P) (hp : φ p ∈ E) : b p = f (φ p) := by
      by_cases h : p.1 ∈ CubeDisk.boundary n
      · rw [hb₁ p h]
        exact haf _ _ (c.charMap_mem_base j p.1 h) hp
      · exact ite_eq_right h
    have c₀ : IsClosed {p : Triv (CubeDisk n) × P | p.1 ∈ CubeDisk.boundary n} :=
      (CubeDisk.isClosed_boundary n).preimage continuous_fst
    have h₁ : ContinuousOn b {p | p.1 ∈ CubeDisk.boundary n} := by
      refine ContinuousOn.congr ?_ hb₁
      exact ha.comp hφ.continuousOn fun p hp => ⟨trivial, c.charMap_mem_base j p.1 hp⟩
    have h₂ : ContinuousOn b (φ ⁻¹' E) :=
      ContinuousOn.congr (hf.comp hφ.continuousOn fun p hp => hp) hb₂
    obtain ⟨k, hk, hkb⟩ := hcell j b (h₁.union_of_isClosed h₂ c₀ (hE.preimage hφ)) (by
      rintro h hh p (hp | hp)
      · rw [hb₁ p hp, hb₁ (h • p) hp, hφG h hh]
        exact haG h _ _ (c.charMap_mem_base j p.1 hp)
      · have hp' : φ (h • p) ∈ E := by rw [hφG h hh]; exact hEG h _ hp
        rw [hb₂ p hp, hb₂ _ hp', hφG h hh]
        exact hfG h _ hp)
    exact ⟨k, hk, fun x w hx => (hkb (x, w) (.inl hx)).trans (hb₁ (x, w) hx),
      fun x w hx => (hkb (x, w) (.inr hx)).trans (hb₂ (x, w) hx)⟩
  choose k hkG hka hkf using key
  have hex (y : X) (hy : y ∈ B) (hyA : y ∉ A) : ∃ q : Σ _ : c.ι, T × CubeDisk n,
      ‖(q.2.2 : Fin n → ℝ)‖ < 1 ∧ q.2.1 • c.charMap q.1 q.2.2 = y := by
    obtain ⟨j, g, x, hx, h⟩ := c.exists_eq y hy hyA
    exact ⟨⟨j, g, x⟩, hx, h⟩
  let F : P × X → Y := fun p =>
    if hp : p.2 ∈ B ∧ p.2 ∉ A then
      (fun q : Σ _ : c.ι, T × CubeDisk n => q.2.1 • k q.1 (q.2.2, q.2.1⁻¹ • p.1))
        (hex p.2 hp.1 hp.2).choose
    else a p
  have hFA (w : P) (x : X) (hx : x ∈ A) : F (w, x) = a (w, x) := dite_eq_right fun h => h.2 hx
  have hFcell (j : c.ι) (w : P) (g : T) (x : CubeDisk n) :
      F (w, g • c.charMap j x) = g • k j (x, g⁻¹ • w) := by
    rcases CubeDisk.norm_lt_one_or_eq_one x with hx | hx
    · have hmem : g • c.charMap j x ∈ B ∧ g • c.charMap j x ∉ A :=
        ⟨c.smul_charMap_mem j g x, (c.smul_charMap_mem_base_iff j g x).not.2 hx.ne⟩
      refine (dite_eq_left hmem).trans ?_
      have hspec := (hex _ hmem.1 hmem.2).choose_spec
      generalize (hex _ hmem.1 hmem.2).choose = q at hspec ⊢
      obtain ⟨j', g', x'⟩ := q
      obtain ⟨hx', hxx'⟩ := hspec
      obtain ⟨rfl, rfl, h3⟩ := c.injective hx' hx hxx'
      have h4 := hkG j' _ h3 (x', g⁻¹ • w)
      change k j' (x', (g'⁻¹ * g) • g⁻¹ • w) = (g'⁻¹ * g) • k j' (x', g⁻¹ • w) at h4
      rw [← mul_smul, mul_inv_cancel_right] at h4
      change g' • k j' (x', g'⁻¹ • w) = _
      rw [h4, ← mul_smul, mul_inv_cancel_left]
    · have hxA := c.charMap_mem_base j x hx
      rw [hFA w _ (c.smul_mem_base g _ hxA), hka j x _ hx, ← haG g _ _ hxA, smul_inv_smul]
  refine ⟨F, ?_, ?_, ?_, hFA⟩
  · refine c.continuousOn_prod_of hA ?_ fun j => ?_
    · exact ha.congr fun p hp => hFA p.1 p.2 hp.2
    · refine Continuous.congr (f := fun q : P × (T × CubeDisk n) =>
        q.2.1 • k j (q.2.2, q.2.1⁻¹ • q.1)) ?_ fun q => (hFcell j q.1 q.2.1 q.2.2).symm
      have h1 : Continuous fun q : P × (T × CubeDisk n) => q.2.1 :=
        continuous_fst.comp continuous_snd
      exact h1.smul ((k j).continuous.comp ((continuous_snd.comp continuous_snd).prodMk
        (h1.inv.smul continuous_fst)))
  · intro g w b hb
    by_cases hbA : b ∈ A
    · rw [hFA _ _ (c.smul_mem_base g b hbA), hFA w b hbA, haG g w b hbA]
    · obtain ⟨j, g', x, -, rfl⟩ := c.exists_eq b hb hbA
      rw [smul_smul, hFcell, hFcell, mul_smul, mul_inv, mul_comm g⁻¹, mul_smul, inv_smul_smul]
  · intro w b hb hbE
    by_cases hbA : b ∈ A
    · rw [hFA _ _ hbA, haf w b hbA hbE]
    · obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq b hb hbA
      have h1 : (g⁻¹ • w, c.charMap j x) ∈ E := by
        have := hEG g⁻¹ _ hbE
        rwa [Prod.smul_mk, inv_smul_smul] at this
      rw [hFcell, hkf j x _ h1, ← hfG g _ h1, Prod.smul_mk, smul_inv_smul]

namespace RelGCWComplex

variable {D : Set X} (K : RelGCWComplex T (univ : Set X) D)

/-- **Extension of equivariant maps, cell by cell.** Let `(X, D)` be a relative `T`-complex and let
`f` be a `T`-map on the closed invariant subset `E` of `P × X`, with `P × D ⊆ E`. Then `f` extends
to `P × X` if all the extension problems on the cells can be solved. -/
theorem exists_extend_equivariant (hE : IsClosed E) (hEG : ∀ (g : T), ∀ p ∈ E, g • p ∈ E)
    (hD : ∀ w, ∀ x ∈ D, (w, x) ∈ E) (hf : ContinuousOn f E)
    (hfG : ∀ (g : T), ∀ p ∈ E, f (g • p) = g • f p)
    (hcell : ∀ n (j : K.cell n), Extends (K.isotropy n j) (Triv (CubeDisk n) × P)
      (cellProblem E (K.charMap n j)) Y) :
    ∃ F : C(P × X, Y), (∀ (g : T) p, F (g • p) = g • F p) ∧ ∀ p ∈ E, F p = f p := by
  classical
  let Stage (m : ℕ) (F : P × X → Y) : Prop := ContinuousOn F (univ ×ˢ K.skeletonLT m) ∧
    (∀ (g : T) w, ∀ x ∈ K.skeletonLT m, F (g • w, g • x) = g • F (w, x)) ∧
    ∀ w, ∀ x ∈ K.skeletonLT m, (w, x) ∈ E → F (w, x) = f (w, x)
  have step (m : ℕ) (F : P × X → Y) : ∃ F' : P × X → Y, Stage m F → Stage (m + 1) F' ∧
      ∀ w, ∀ x ∈ K.skeletonLT m, F' (w, x) = F (w, x) := by
    by_cases h : Stage m F
    · obtain ⟨F', h₁, h₂, h₃, h₄⟩ := (K.cells m).exists_extend_equivariant
        (K.isClosed_skeletonLT m) hE hEG hf hfG F h.1 h.2.1 h.2.2 (hcell m)
      exact ⟨F', fun _ => ⟨⟨h₁, h₂, h₃⟩, h₄⟩⟩
    · exact ⟨F, fun h' => (h h').elim⟩
  choose next hnext using step
  let seq : ℕ → P × X → Y := fun m => Nat.rec f (fun m F => next m F) m
  have hseq (m : ℕ) : Stage m (seq m) := by
    induction m with
    | zero =>
      have h : K.skeletonLT 0 = D := K.skeletonLT_zero
      refine ⟨hf.mono fun p hp => ?_, fun g w x hx => ?_, fun _ _ _ _ => rfl⟩
      · exact hD p.1 p.2 (h ▸ hp.2)
      · exact hfG g (w, x) (hD w x (h ▸ hx))
    | succ m ih => exact (hnext m _ ih).1
  have hcoh (m k : ℕ) (w : P) (x : X) (hx : x ∈ K.skeletonLT m) :
      seq (m + k) (w, x) = seq m (w, x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hx' := K.skeletonLT_mono (Nat.le_add_right m k) hx
      exact ((hnext _ _ (hseq (m + k))).2 w x hx').trans ih
  have hmem (x : X) : ∃ m, x ∈ K.skeletonLT m :=
    mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset (mem_univ x))
  let F : P × X → Y := fun p => seq (Nat.find (hmem p.2)) p
  have hF (m : ℕ) (w : P) (x : X) (hx : x ∈ K.skeletonLT m) : F (w, x) = seq m (w, x) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.find_min' (hmem x) hx)
    change seq (Nat.find (hmem x)) (w, x) = _
    rw [hk, hcoh _ k w x (Nat.find_spec (hmem x))]
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← univ_prod_univ]
    exact K.continuousOn_prod_of_skeletonLT fun m => (hseq m).1.congr fun p hp => hF m p.1 p.2 hp.2
  refine ⟨⟨F, hFc⟩, fun g ⟨w, x⟩ => ?_, fun ⟨w, x⟩ hp => ?_⟩
  · obtain ⟨m, hm⟩ := hmem x
    exact (hF m _ _ (K.smul_mem_skeletonLT g hm)).trans
      (((hseq m).2.1 g w x hm).trans (congrArg (g • ·) (hF m w x hm).symm))
  · obtain ⟨m, hm⟩ := hmem x
    exact (hF m w x hm).trans ((hseq m).2.2 w x hm hp)

end RelGCWComplex

end TopComb
