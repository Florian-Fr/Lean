module

public import TopComb.PolygonComplexes.Polygons
public import TopComb.TutteHomotopy.Indecomposable

/-!
# The Tutte graph of a modular cut, and the path theorem

Let `Γ` be a modular cut in a finite geometric lattice `L`: an upper set that contains the
intersection of any two of its members that form a modular pair. The *Tutte graph* of `Γ` has the
coatoms outside `Γ` as vertices. Two of them are adjacent if their intersection has corank two and
they do not cover the lattice; this means that the intersection is indecomposable.

* `TopComb.TutteHomotopy.exists_walk_on`: **Tutte's path theorem**. Two coatoms outside `Γ` above an
  indecomposable flat `F` are connected by a path of coatoms above `F`.
* `TopComb.TutteHomotopy.exists_indecomposable_onFlat`: the intersection of the coatoms of a path is
  above an indecomposable flat.
* `TopComb.TutteHomotopy.tutteGraph_preconnected`: the graph is connected if `⊥` is indecomposable.
* `TopComb.TutteHomotopy.tutteGraph_preconnected_of_forall`: the graph is connected if no two of its
  vertices with an intersection of corank two cover the lattice.

## References

* W. T. Tutte, *A homotopy theorem for matroids. I*, Trans. Amer. Math. Soc. 88 (1958), 144–160.
* M. Baker, T. Jin, O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
  arXiv:2601.02582, Section 2.3.
-/

@[expose] public section

open SimpleGraph TopComb.PolygonComplexes

namespace TopComb.TutteHomotopy

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- A **modular cut**: an upper set that contains the intersection of two of its members `F` and `G`
if `rk F + rk G = rk (F ⊔ G) + rk (F ⊓ G)`. -/
structure IsModularCut (Γ : Set L) : Prop where
  /-- The set is closed under passing to larger elements. -/
  isUpperSet : IsUpperSet Γ
  /-- The set is closed under the intersection of modular pairs. -/
  inf_mem : ∀ ⦃F G : L⦄, F ∈ Γ → G ∈ Γ → rk F + rk G = rk (F ⊔ G) + rk (F ⊓ G) → F ⊓ G ∈ Γ

/-- The coatoms outside of `Γ`, the vertices of the Tutte graph. -/
abbrev OffCoatom (Γ : Set L) : Type _ := {X : L // IsCoatom X ∧ X ∉ Γ}

/-- The **Tutte graph** of `Γ`: two different coatoms outside of `Γ` are adjacent if their
intersection has corank two and some atom lies below neither of them. -/
def tutteGraph (Γ : Set L) : SimpleGraph (OffCoatom Γ) where
  Adj X Y := X ≠ Y ∧ rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : L) ∧ ¬ Covering X.1 Y.1
  symm := ⟨fun X Y h => ⟨h.1.symm, by rw [inf_comm]; exact h.2.1, fun h' => h.2.2 h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- All coatoms of the walk lie above `F`. -/
def OnFlat {Γ : Set L} (F : L) {X Y : OffCoatom Γ} (p : (tutteGraph Γ).Walk X Y) : Prop :=
  ∀ Z ∈ p.support, F ≤ Z.1

section OnFlat

variable {Γ : Set L} {F G : L} {X Y Z : OffCoatom Γ}

theorem onFlat_nil : OnFlat F (Walk.nil : (tutteGraph Γ).Walk X X) ↔ F ≤ X.1 := by
  simp [OnFlat]

theorem onFlat_cons {h : (tutteGraph Γ).Adj X Y} {p : (tutteGraph Γ).Walk Y Z} :
    OnFlat F (.cons h p) ↔ F ≤ X.1 ∧ OnFlat F p := by
  simp [OnFlat]

theorem onFlat_append {p : (tutteGraph Γ).Walk X Y} {q : (tutteGraph Γ).Walk Y Z} :
    OnFlat F (p.append q) ↔ OnFlat F p ∧ OnFlat F q := by
  simp only [OnFlat, Walk.mem_support_append_iff]
  exact ⟨fun h => ⟨fun Z hZ => h Z (.inl hZ), fun Z hZ => h Z (.inr hZ)⟩,
    fun h Z hZ => hZ.elim (h.1 Z) (h.2 Z)⟩

theorem onFlat_reverse {p : (tutteGraph Γ).Walk X Y} : OnFlat F p.reverse ↔ OnFlat F p := by
  simp [OnFlat]

theorem OnFlat.mono {p : (tutteGraph Γ).Walk X Y} (h : OnFlat F p) (hG : G ≤ F) : OnFlat G p :=
  fun Z hZ => hG.trans (h Z hZ)

theorem OnFlat.start {p : (tutteGraph Γ).Walk X Y} (h : OnFlat F p) : F ≤ X.1 :=
  h X p.start_mem_support

theorem OnFlat.stop {p : (tutteGraph Γ).Walk X Y} (h : OnFlat F p) : F ≤ Y.1 :=
  h Y p.end_mem_support

end OnFlat

variable [Finite L] [IsUpperModularLattice L] [IsAtomistic L] {Γ : Set L} {F K T U V W : L}
  {X Y Z : OffCoatom Γ}

/-! ### Modular cuts -/

section ModularCut

variable (hΓ : IsModularCut Γ)
include hΓ

omit [IsAtomistic L] in
/-- A flat of corank two below two different coatoms in `Γ` lies in `Γ`. -/
theorem IsModularCut.mem_of_two {A B : L} (hK : rk K + 2 = rk (⊤ : L)) (hA : IsCoatom A)
    (hB : IsCoatom B) (hne : A ≠ B) (hKA : K ≤ A) (hKB : K ≤ B) (hAΓ : A ∈ Γ) (hBΓ : B ∈ Γ) :
    K ∈ Γ := by
  have h := inf_eq_of_corank_two hK hA hB hne hKA hKB
  rw [← h]
  refine hΓ.inf_mem hAΓ hBΓ ?_
  rw [hA.sup_eq_top_of_ne hB hne, h]
  have := isCoatom_iff_rk.1 hA
  have := isCoatom_iff_rk.1 hB
  omega

omit [IsAtomistic L] in
/-- If one coatom above a flat of corank two is not in `Γ`, there is at most one coatom in `Γ`
above this flat. -/
theorem IsModularCut.notMem_of_ne {A B : L} (hK : rk K + 2 = rk (⊤ : L)) (hKX : K ≤ X.1)
    (hA : IsCoatom A) (hKA : K ≤ A) (hAΓ : A ∈ Γ) (hB : IsCoatom B) (hKB : K ≤ B) (hne : B ≠ A) :
    B ∉ Γ := fun hBΓ =>
  X.2.2 (hΓ.isUpperSet hKX (hΓ.mem_of_two hK hB hA hne hKB hKA hBΓ hAΓ))

omit [IsAtomistic L] in
/-- If a coatom `N ∈ Γ` intersects a flat `U ∈ Γ` in a flat `K` that is covered by `U`, then `K`
lies in `Γ`. -/
theorem IsModularCut.mem_of_covBy {N : L} (hN : IsCoatom N) (hNΓ : N ∈ Γ) (hU : U ∈ Γ)
    (hKU : K ⋖ U) (hKN : K ≤ N) (hUN : ¬ U ≤ N) : K ∈ Γ := by
  have h := inf_eq_of_not_le hKU.le (rk_of_covBy hKU).le hKN hUN
  rw [← h]
  refine hΓ.inf_mem hU hNΓ ?_
  rw [h, sup_comm, hN.2 _ (left_lt_sup.2 hUN)]
  have := isCoatom_iff_rk.1 hN
  have := rk_of_covBy hKU
  omega

/-- A flat outside of `Γ` lies below a coatom outside of `Γ`. -/
theorem IsModularCut.exists_offCoatom (hT : T ≠ ⊤) (h : T ∉ Γ) : ∃ H : OffCoatom Γ, T ≤ H.1 := by
  induction T using (wellFounded_gt (α := L)).induction with
  | _ T ih =>
    by_cases hT' : IsCoatom T
    · exact ⟨⟨T, hT', h⟩, le_rfl⟩
    obtain ⟨p, hp, -, hpT⟩ := exists_atom_of_lt hT.lt_top
    obtain ⟨H, hH, hTH, hpH⟩ := exists_coatom_not_le hp hpT
    obtain ⟨q, hq, hqH, hqT⟩ := exists_atom_of_lt (hTH.lt_of_ne fun h' => hT' (h' ▸ hH))
    have r := rk_lt_top hT
    have r' : rk T + 1 ≠ rk (⊤ : L) := fun h' => hT' (isCoatom_iff_rk.2 h')
    have key : ∀ {p : L}, IsAtom p → ¬ p ≤ T → T ⊔ p ∉ Γ → ∃ H : OffCoatom Γ, T ≤ H.1 := by
      intro p hp hpT hpΓ
      obtain ⟨H, hH⟩ := ih _ (covBy_sup_atom hp hpT).lt
        (fun h' => by have := rk_sup_atom hp hpT; rw [h'] at this; omega) hpΓ
      exact ⟨H, le_sup_left.trans hH⟩
    by_cases h₁ : T ⊔ p ∈ Γ
    swap
    · exact key hp hpT h₁
    by_cases h₂ : T ⊔ q ∈ Γ
    swap
    · exact key hq hqT h₂
    have hne : T ⊔ p ≠ T ⊔ q := fun h' => hpH (le_sup_right.trans (h'.le.trans (sup_le hTH hqH)))
    have hle : ¬ T ⊔ p ≤ T ⊔ q := fun h' => hne (eq_of_rk_le h'
      (by rw [rk_sup_atom hp hpT, rk_sup_atom hq hqT]))
    have hinf := inf_eq_of_not_le le_sup_left (rk_sup_atom hp hpT).le
      (le_sup_left : T ≤ T ⊔ q) hle
    refine absurd (hinf ▸ hΓ.inf_mem h₁ h₂ ?_) h
    rw [hinf, rk_sup_of_covBy (covBy_sup_atom hp hpT) (covBy_sup_atom hq hqT) hne,
      rk_sup_atom hp hpT, rk_sup_atom hq hqT]
    omega

end ModularCut

/-! ### Adjacent coatoms -/

theorem indecomposable_of_adj (h : (tutteGraph Γ).Adj X Y) : Indecomposable (X.1 ⊓ Y.1) :=
  (indecomposable_inf_iff X.2.1 Y.2.1 (fun h' => h.1 (Subtype.ext h')) h.2.1).2 h.2.2

theorem adj_of_le (hK : Indecomposable K) (hr : rk K + 2 = rk (⊤ : L)) (hX : K ≤ X.1)
    (hY : K ≤ Y.1) (hne : X ≠ Y) : (tutteGraph Γ).Adj X Y := by
  have hne' : X.1 ≠ Y.1 := fun h' => hne (Subtype.ext h')
  have h := inf_eq_of_corank_two hr X.2.1 Y.2.1 hne' hX hY
  exact ⟨hne, h ▸ hr, (indecomposable_inf_iff X.2.1 Y.2.1 hne' (h ▸ hr)).1 (h ▸ hK)⟩

theorem adj_iff_indecomposable : (tutteGraph Γ).Adj X Y ↔
    X ≠ Y ∧ rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : L) ∧ Indecomposable (X.1 ⊓ Y.1) :=
  ⟨fun h => ⟨h.1, h.2.1, indecomposable_of_adj h⟩,
    fun h => adj_of_le h.2.2 h.2.1 inf_le_left inf_le_right h.1⟩

/-- Above an indecomposable flat of corank two there is a second coatom outside of `Γ`. -/
theorem exists_offCoatom_ne (hΓ : IsModularCut Γ) (hK : Indecomposable K)
    (hr : rk K + 2 = rk (⊤ : L)) (hX : K ≤ X.1) : ∃ Y : OffCoatom Γ, K ≤ Y.1 ∧ Y ≠ X := by
  obtain ⟨A, hA, hKA, hAX, -⟩ := hK.exists_third hr X.2.1 X.2.1 hX hX
  by_cases hAΓ : A ∈ Γ
  · obtain ⟨B, hB, hKB, hBX, hBA⟩ := hK.exists_third hr X.2.1 hA hX hKA
    exact ⟨⟨B, hB, hΓ.notMem_of_ne hr hX hA hKA hAΓ hB hKB hBA⟩, hKB,
      fun h => hBX (congrArg Subtype.val h)⟩
  · exact ⟨⟨A, hA, hAΓ⟩, hKA, fun h => hAX (congrArg Subtype.val h)⟩

/-- The intersection of the coatoms of a walk contains an indecomposable flat. -/
theorem exists_indecomposable_onFlat (p : (tutteGraph Γ).Walk X Y) :
    ∃ F, Indecomposable F ∧ OnFlat F p := by
  induction p with
  | @nil X => exact ⟨X.1, indecomposable_of_isCoatom X.2.1, onFlat_nil.2 le_rfl⟩
  | @cons X Y Z h p ih =>
    obtain ⟨F, hF, hp⟩ := ih
    exact ⟨X.1 ⊓ F, (indecomposable_of_isCoatom X.2.1).inf hF
      fun hc => h.2.2 (hc.mono le_rfl hp.start),
      onFlat_cons.2 ⟨inf_le_left, hp.mono inf_le_right⟩⟩

/-! ### The path theorem -/

/-- Let `K ≤ Y` be a flat of corank two and let `V`, `W` be flats that cover `F ≤ K` and do not lie
below `Y`, such that `V ⊔ W ⊔ K = ⊤`. Then `V ⊔ K` or `W ⊔ K` is a coatom outside of `Γ`. -/
theorem exists_offCoatom_sup (hΓ : IsModularCut Γ) (hK : rk K + 2 = rk (⊤ : L)) (hKY : K ≤ Y.1)
    (hFK : F ≤ K) (hV : F ⋖ V) (hW : F ⋖ W) (hVY : ¬ V ≤ Y.1) (hWY : ¬ W ≤ Y.1)
    (h : V ⊔ W ⊔ K = ⊤) : ∃ H : OffCoatom Γ, H ≠ Y ∧ K ≤ H.1 ∧ (V ≤ H.1 ∨ W ≤ H.1) := by
  have key : ∀ {V}, F ⋖ V → ¬ V ≤ Y.1 → IsCoatom (V ⊔ K) := fun hV hVY =>
    isCoatom_iff_rk.2 (by rw [rk_sup_of_covBy_left hV hFK fun h => hVY (h.trans hKY)]; omega)
  have hV' := key hV hVY
  have hW' := key hW hWY
  by_cases hVΓ : V ⊔ K ∈ Γ
  · have hne : W ⊔ K ≠ V ⊔ K := fun h' => hV'.1 (top_unique (h ▸ sup_le
      (sup_le le_sup_left (le_sup_left.trans h'.le)) le_sup_right))
    exact ⟨⟨_, hW', hΓ.notMem_of_ne hK hKY hV' le_sup_right hVΓ hW' le_sup_right hne⟩,
      fun h => hWY (h ▸ le_sup_left), le_sup_right, .inr le_sup_left⟩
  · exact ⟨⟨_, hV', hVΓ⟩, fun h => hVY (h ▸ le_sup_left), le_sup_right, .inl le_sup_left⟩

/-- **Tutte's path theorem.** Two coatoms outside of the modular cut `Γ` that contain the
indecomposable flat `F` are connected by a path in the Tutte graph whose coatoms contain `F`. -/
theorem exists_walk_on (hΓ : IsModularCut Γ) (hF : Indecomposable F) (hX : F ≤ X.1)
    (hY : F ≤ Y.1) : ∃ p : (tutteGraph Γ).Walk X Y, OnFlat F p := by
  induction F using (wellFounded_gt (α := L)).induction generalizing X Y with
  | _ F ih =>
    by_cases hne : X = Y
    · subst hne
      exact ⟨.nil, onFlat_nil.2 hX⟩
    have hne' : X.1 ≠ Y.1 := fun h => hne (Subtype.ext h)
    have rX := isCoatom_iff_rk.1 X.2.1
    have rFX : rk F < rk X.1 := rk_lt (hX.lt_of_ne fun h =>
      hne' (coatom_eq_of_le X.2.1 Y.2.1 (h ▸ hY)))
    by_cases hr : rk F + 2 = rk (⊤ : L)
    · exact ⟨.cons (adj_of_le hF hr hX hY hne) .nil, onFlat_cons.2 ⟨hX, onFlat_nil.2 hY⟩⟩
    have iX := indecomposable_of_isCoatom X.2.1
    obtain ⟨U₁, hFU₁, hU₁X, hU₁, -⟩ := exists_indecomposable_covBy_not_le iX hF hX le_rfl
      fun h => by have := rk_le h; omega
    have r₁ := rk_of_covBy hFU₁
    obtain ⟨U, hU₁U, hUX, hU, -⟩ := exists_indecomposable_covBy_not_le iX hU₁ hU₁X le_rfl
      fun h => by have := rk_le h; omega
    have r₂ := rk_of_covBy hU₁U
    have hFU := hFU₁.le.trans hU₁U.le
    obtain ⟨V, W, hFV, hVU, hFW, hWU, hVW, hV, hW⟩ := exists_two_indecomposable hU hF hFU
      (by omega)
    by_cases hVY : V ≤ Y.1
    · obtain ⟨p, hp⟩ := ih V hFV.lt hV (hVU.le.trans hUX) hVY
      exact ⟨p, hp.mono hFV.le⟩
    by_cases hWY : W ≤ Y.1
    · obtain ⟨p, hp⟩ := ih W hFW.lt hW (hWU.le.trans hUX) hWY
      exact ⟨p, hp.mono hFW.le⟩
    have hsup : V ⊔ W = U := (hVU.eq_or_eq le_sup_left (sup_le hVU.le hWU.le)).resolve_left
      fun h' => hVW (hFV.eq_or_eq hFW.le (le_sup_right.trans_eq h') |>.resolve_left hFW.ne').symm
    obtain ⟨K, hK, hFK, hKY, hKU, hrK⟩ := exists_indecomposable_complement
      (indecomposable_of_isCoatom Y.2.1) hF hY hFU
      (Y.2.1.2 _ (left_lt_sup.2 fun h => hVY (hVU.le.trans h)))
    have hrK' : rk K + 2 = rk (⊤ : L) := by omega
    obtain ⟨H, hHY, hKH, hH⟩ := exists_offCoatom_sup hΓ hrK' hKY hFK hFV hFW hVY hWY
      (by rw [hsup, sup_comm, hKU])
    have fin : ∀ {V}, F ⋖ V → V ⋖ U → Indecomposable V → V ≤ H.1 →
        ∃ p : (tutteGraph Γ).Walk X Y, OnFlat F p := by
      intro V hFV hVU hV hVH
      obtain ⟨p, hp⟩ := ih V hFV.lt hV (hVU.le.trans hUX) hVH
      exact ⟨p.append (.cons (adj_of_le hK hrK' hKH hKY hHY) .nil), onFlat_append.2
        ⟨hp.mono hFV.le, onFlat_cons.2 ⟨hFV.le.trans hVH, onFlat_nil.2 hY⟩⟩⟩
    exact hH.elim (fin hFV hVU hV) (fin hFW hWU hW)

/-- **The Tutte graph is connected** if `⊥` is indecomposable, that is, if the matroid is
connected. -/
theorem tutteGraph_preconnected (hΓ : IsModularCut Γ) (h : Indecomposable (⊥ : L)) :
    (tutteGraph Γ).Preconnected := fun _ _ =>
  let ⟨p, _⟩ := exists_walk_on hΓ h bot_le bot_le
  ⟨p⟩

/-- Relative complements in an interval: if `T ≤ S`, `T ≤ U` and `S ⊔ U = ⊤`, there is a flat `R`
between `T` and `S` with `R ⊔ U = ⊤` and `rk R + rk U = rk ⊤ + rk T`. -/
theorem exists_complement_le {S : L} (h : T ≤ S) (hTU : T ≤ U) (hSU : S ⊔ U = ⊤) :
    ∃ R, T ≤ R ∧ R ≤ S ∧ R ⊔ U = ⊤ ∧ rk R + rk U = rk (⊤ : L) + rk T := by
  induction U using (wellFounded_gt (α := L)).induction generalizing T with
  | _ U ih =>
    by_cases hU : U = ⊤
    · subst hU
      exact ⟨T, le_rfl, h, by simp, by omega⟩
    obtain ⟨p, hp, hpS, hpU⟩ := exists_isAtom_le_not_le (x := U) (y := S)
      fun h' => hU (by rwa [sup_eq_right.2 h'] at hSU)
    have h₁ := rk_sup_atom hp hpU
    have h₂ := rk_sup_atom hp fun h' => hpU (h'.trans hTU)
    obtain ⟨R, hTR, hRS, hRU, hr⟩ := ih (U ⊔ p) (covBy_sup_atom hp hpU).lt (sup_le h hpS)
      (sup_le_sup_right hTU p) (top_unique (hSU ▸ sup_le_sup_left le_sup_left S))
    refine ⟨R, le_sup_left.trans hTR, hRS, ?_, by omega⟩
    rwa [sup_left_comm, sup_eq_left.2 (le_sup_right.trans hTR), sup_comm] at hRU

/-- **The Tutte graph is connected** if no two of its vertices with an intersection of corank two
cover the lattice. -/
theorem tutteGraph_preconnected_of_forall (hΓ : IsModularCut Γ)
    (h : ∀ X Y : OffCoatom Γ, X ≠ Y → rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : L) → ¬ Covering X.1 Y.1) :
    (tutteGraph Γ).Preconnected := by
  suffices H : ∀ (F : L) (X Y : OffCoatom Γ), X.1 ⊓ Y.1 = F → (tutteGraph Γ).Reachable X Y from
    fun X Y => H _ X Y rfl
  intro F
  induction F using (wellFounded_gt (α := L)).induction with
  | _ F ih =>
    intro X Y hXY
    by_cases hne : X = Y
    · exact hne ▸ .rfl
    have hFX : F ≤ X.1 := hXY ▸ inf_le_left
    have hFY : F ≤ Y.1 := hXY ▸ inf_le_right
    by_cases hr : rk F + 2 = rk (⊤ : L)
    · exact Adj.reachable ⟨hne, hXY ▸ hr, h X Y hne (hXY ▸ hr)⟩
    have rX := isCoatom_iff_rk.1 X.2.1
    have rFX : rk F < rk X.1 := rk_lt (hFX.lt_of_ne fun h =>
      hne (Subtype.ext (coatom_eq_of_le X.2.1 Y.2.1 (h ▸ hFY))))
    obtain ⟨U, hFU, hUX, hrU⟩ := exists_between hFX (k := rk F + 2) (by omega) (by omega)
    have notY : ∀ {V}, V ≤ X.1 → rk F < rk V → ¬ V ≤ Y.1 := fun hVX hr hVY =>
      hr.not_ge (rk_le (hXY ▸ le_inf hVX hVY))
    obtain ⟨p, hp, hpU, hpF⟩ := exists_atom_of_lt (hFU.lt_of_ne fun h => by rw [← h] at hrU; omega)
    have rp := rk_sup_atom hp hpF
    have hpU' : F ⊔ p ≤ U := sup_le hFU hpU
    obtain ⟨q, hq, hqU, hqp⟩ := exists_atom_of_lt
      (hpU'.lt_of_ne fun h => by rw [h] at rp; omega)
    have hqF : ¬ q ≤ F := fun h => hqp (h.trans le_sup_left)
    have rq := rk_sup_atom hq hqF
    have rpq := rk_sup_atom hq hqp
    have hsup : F ⊔ p ⊔ (F ⊔ q) = U := eq_of_rk_le (sup_le hpU' (sup_le hFU hqU)) (by
      have := rk_le (sup_le_sup_left le_sup_right _ : F ⊔ p ⊔ q ≤ F ⊔ p ⊔ (F ⊔ q))
      omega)
    obtain ⟨K, hFK, hKY, hKU, hrK⟩ := exists_complement_le hFY hFU
      (Y.2.1.2 _ (left_lt_sup.2 (notY hUX (by omega))))
    have hrK' : rk K + 2 = rk (⊤ : L) := by omega
    obtain ⟨H, hHY, hKH, hH⟩ := exists_offCoatom_sup hΓ hrK' hKY hFK (covBy_sup_atom hp hpF)
      (covBy_sup_atom hq hqF) (notY (hpU'.trans hUX) (by omega))
      (notY (sup_le hFX (hqU.trans hUX)) (by omega)) (by rw [hsup, sup_comm, hKU])
    have hHY' := inf_eq_of_corank_two hrK' H.2.1 Y.2.1 (fun h => hHY (Subtype.ext h)) hKH hKY
    have hlt : F < X.1 ⊓ H.1 := by
      rcases hH with hH | hH
      · exact (covBy_sup_atom hp hpF).lt.trans_le (le_inf (hpU'.trans hUX) hH)
      · exact (covBy_sup_atom hq hqF).lt.trans_le (le_inf (sup_le hFX (hqU.trans hUX)) hH)
    exact (ih _ hlt X H rfl).trans (Adj.reachable ⟨hHY, hHY' ▸ hrK', h H Y hHY (hHY' ▸ hrK')⟩)

end TopComb.TutteHomotopy
