module

public import TopComb.GraphAsymptotics.ConeTorZero
public import TopComb.GraphAsymptotics.LinkCone
public import TopComb.GraphAsymptotics.PartModule
public import TopComb.GraphAsymptotics.StarLinks

/-!
# The homology of iterated cones for systems of links

Let the ends in a finite set `X` be placed at the ends of words and at multisets, and let a system
of links be given such that the two ends of each link are elements of `X`. Each link gives a pair of
elements of `X` and therefore a cone. The homology of the iterated cone of the module of tuples of
words and multisets is computed by induction: the vertex map for a link between a word and another
component is injective, and its cokernel is the module for the system after the gluing of the word.

For a graph without vertices of degree two, the links at the midpoints of the edges give the modules
of Lemma 6.7 of arXiv:2510.00201.

## Main definitions

* `TopComb.GraphAsymptotics.pairCone`: the cone datum of a pair of ends.
* `TopComb.GraphAsymptotics.EndPlacement.glue`: the placement of the ends after the gluing of a
  word.
* `TopComb.Multigraph.starPlacement`: the placement of the ends of all half-edges.

## Main results

* `TopComb.GraphAsymptotics.ComponentLinks.hasSmallDim_coneTor`: **the dimensions of `Tor_p` are
  small** with the number of classes of linked components without a multiset as the exponent.
* `TopComb.GraphAsymptotics.ComponentLinks.letterDim_coneTor_zero`: **the dimension of `Tor_0`.**
* `TopComb.Multigraph.hasSmallDim_coneTor_star`,
  `TopComb.Multigraph.letterDim_coneTor_star_zero`: the case of a graph.
* `TopComb.Multigraph.isSmall_finrank_quotient_star`,
  `TopComb.Multigraph.isSmall_finrank_ker_star`: the cokernel and the kernel of the
  difference of the actions of two half-edges on `Tor_p` have a smaller exponent.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

/-- **The cone datum of a pair of ends.** -/
def pairCone {X : Type u} (a : Bool → X) : ConeDatum X where
  ends := Set.range a
  index := PUnit
  pos _ := a false
  neg _ := a true
  pos_mem _ := ⟨_, rfl⟩
  neg_mem _ := ⟨_, rfl⟩

variable {X W M : Type u} [Fintype X] {I : Type} {F : Type u} [Field F]

/-! ### The gluing of a word -/

namespace EndPlacement

open WordsAndSets

variable (ε : EndPlacement X W M) {c : LetterContent X I} {a : Bool → X} {b : Bool} {i : W}
  {σ : Bool} {y : ComponentEnd {w // w ≠ i} M} [Finite W] [Finite M]

/-- **The vertex map for a pair of ends** with components is, up to an isomorphism of the source,
the difference of the maps that add a letter at the two components, in any order. -/
theorem exists_vertexLinear_eq {x x' : ComponentEnd W M} (b : Bool)
    (hx : ε.place (a b) = some x) (hx' : ε.place (a !b) = some x') :
    ∃ e : ((pairCone a).index → ShiftModule (ε.partModule I F) c) ≃ₗ[F]
      (ShiftPart W M c.content →₀ F), ∀ z, vertexLinear (pairCone a) (ε.partModule I F) c z =
        letterSub F c.content x x' (e z) := by
  let e := (LinearEquiv.funUnique PUnit F (ShiftModule (ε.partModule I F) c)).trans
    (ε.shiftEquiv c F)
  have h (z) : vertexLinear (pairCone a) (ε.partModule I F) c z =
      actionMap (ε.partModule I F) (a false) c (z ⟨⟩) -
        actionMap (ε.partModule I F) (a true) c (z ⟨⟩) :=
    (vertexLinear_apply _ _ _ _).trans (Fintype.sum_unique (ι := PUnit) _)
  cases b with
  | false => exact ⟨e, fun z => (h z).trans (ε.actionMap_sub_actionMap hx hx' _)⟩
  | true =>
    refine ⟨e.trans (LinearEquiv.neg F), fun z => (h z).trans ?_⟩
    refine (ε.actionMap_sub_actionMap hx' hx _).trans ?_
    refine Eq.trans ?_ (map_neg (letterSub F c.content x x') (e z)).symm
    exact (neg_sub (Finsupp.lmapDomain F F (letter x) (e z))
      (Finsupp.lmapDomain F F (letter x') (e z))).symm

theorem range_vertexLinear_pairCone {x x' : ComponentEnd W M} (hx : ε.place (a false) = some x)
    (hx' : ε.place (a true) = some x') :
    LinearMap.range (vertexLinear (pairCone a) (ε.partModule I F) c) =
      LinearMap.range (letterSub F c.content x x') := by
  obtain ⟨e, he⟩ := ε.exists_vertexLinear_eq (F := F) (c := c) false hx hx'
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨e z, (he z).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨e.symm z, (he _).trans (congrArg _ (e.apply_symm_apply z))⟩

variable (hx : ε.place (a b) = some (.inl (i, σ))) (hy : ε.place (a !b) = some (y.incl i))
include hx hy

omit [Fintype X] [Finite W] [Finite M] in
theorem ne_of_notMem_range {h : X} (hh : h ∉ Set.range a) {x : ComponentEnd W M}
    (h1 : ε.place h = some x) : x ≠ .inl (i, σ) ∧ (x = y.incl i → ∃ m, x = .inr m) := by
  refine ⟨fun h2 => hh ⟨b, ε.eq_of_eq hx (h2 ▸ h1)⟩, fun h2 => ?_⟩
  rcases x with z | m
  · exact absurd ⟨!b, ε.eq_of_eq (hy.trans (congrArg some h2.symm)) h1⟩ hh
  · exact ⟨m, rfl⟩

/-- **The placement of the ends after the gluing of a word** along the pair `a` of ends. The two
glued ends have no component. -/
def glue : EndPlacement X {w // w ≠ i} M where
  place h := if h ∈ Set.range a then none else (ε.place h).map (ComponentEnd.merge i y)
  eq_of_eq {h h' z} h1 h2 := by
    by_cases h3 : h ∈ Set.range a
    · rw [ite_eq_left h3] at h1; cases h1
    by_cases h4 : h' ∈ Set.range a
    · rw [ite_eq_left h4] at h2; cases h2
    rw [ite_eq_right h3, Option.map_eq_some_iff] at h1
    rw [ite_eq_right h4, Option.map_eq_some_iff] at h2
    obtain ⟨x, h1, h5⟩ := h1
    obtain ⟨x', h2, h6⟩ := h2
    have h7 := ε.ne_of_notMem_range hx hy h3 h1
    have h8 := ε.ne_of_notMem_range hx hy h4 h2
    obtain rfl := ComponentEnd.eq_of_merge_eq h7.1 h7.2 h8.1 h8.2 h5 h6
    rcases x with x | m
    · exact ε.eq_of_eq h1 h2
    · cases h5

variable (I F)

/-- **The gluing of a word as a morphism of letter modules.** -/
def glueHom : (killEnds (pairCone a).ends).obj (ε.partModule I F) ⟶
    (ε.glue hx hy).partModule I F :=
  partHom (Set.range a) (join i σ y) (content_join y)
    (fun h => by
      change (if h ∈ Set.range a then none else _) = none ↔ _
      split_ifs with hh
      · exact iff_of_true rfl (Or.inl hh)
      · rw [Option.map_eq_none_iff, or_iff_right hh])
    (fun h hh x z h1 h2 l p => by
      have h3 := ε.ne_of_notMem_range hx hy hh h1
      obtain rfl : ComponentEnd.merge i y x = z := by
        replace h2 : (if h ∈ Set.range a then none else _) = some z := h2
        rw [ite_eq_right hh, h1] at h2
        exact Option.some_injective _ h2
      exact join_addLetter y h3.1 h3.2 l p)

variable {I F}

/-- **The gluing of a word is the cokernel of the vertex map**, which is injective. -/
theorem exists_shortExact_glueHom : ∃ h, (ShortComplex.mk
    ((vertexMap (pairCone a)).app (ε.partModule I F)) (ε.glueHom I F hx hy) h).ShortExact := by
  have key (c : LetterContent X I) : Function.Injective
      (((vertexMap (pairCone a)).app (ε.partModule I F)).app c).hom ∧ Function.Exact
      (((vertexMap (pairCone a)).app (ε.partModule I F)).app c).hom
        ((ε.glueHom I F hx hy).app c).hom := by
    obtain ⟨e, he⟩ := ε.exists_vertexLinear_eq (F := F) (c := c) b hx hy
    have h1 : (((vertexMap (pairCone a)).app (ε.partModule I F)).app c).hom =
        (letterSub F c.content (.inl (i, σ)) (y.incl i)).comp e.toLinearMap :=
      (vertexMap_app_app _ _ _).trans (LinearMap.ext he)
    rw [h1]
    refine ⟨(injective_letterSub F c.content
      (ComponentEnd.component_incl_ne i y)).comp e.injective, fun p => ?_⟩
    exact (exact_letterSub_joinPart F c.content y p).trans (e.surjective.range_comp
      (letterSub F c.content (.inl (i, σ)) (y.incl i)) ▸ Iff.rfl)
  have h0 : (vertexMap (pairCone a)).app (ε.partModule I F) ≫ ε.glueHom I F hx hy = 0 := by
    ext c : 2
    exact ModuleCat.hom_ext (LinearMap.ext fun z => (key c).2.apply_apply_eq_zero z)
  refine ⟨h0, ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_evaluation _).2 fun c =>
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (key c).2) ?_ ?_⟩
  · exact (NatTrans.mono_iff_mono_app _).2 fun c => (ModuleCat.mono_iff_injective _).2 (key c).1
  · exact (NatTrans.epi_iff_epi_app _).2 fun c => (ModuleCat.epi_iff_surjective _).2
      (surjective_lmapDomain_joinPart F c.content y)

end EndPlacement

/-! ### Systems of links -/

section Links

variable {L : Type u} {A : ComponentLinks W M L} {ε : EndPlacement X W M} {a : L → Bool → X}

omit [Fintype X] in
theorem disjoint_pairCone_ends (ha : Function.Injective (Function.uncurry a)) {e e' : L}
    (h : e ≠ e') : Disjoint (pairCone (a e)).ends (pairCone (a e')).ends := by
  rw [Set.disjoint_left]
  rintro _ ⟨b, rfl⟩ ⟨b', h'⟩
  exact h (congrArg Prod.fst (ha (a₁ := (e, b)) (a₂ := (e', b')) h'.symm))

variable [Finite W] [Finite M]

/-- **Growth of `Tor_p` for a system of links**, Lemma 6.7 of arXiv:2510.00201. The ends of the
links are different elements `a e b` of `X`, and these are placed at the components that are linked.
Then the dimensions of `Tor_p` of the module of tuples of words and multisets are small. The
exponent is the number of the classes of linked components without a multiset, and the links are in
any order. -/
theorem ComponentLinks.hasSmallDim_coneTor (A : ComponentLinks W M L) (ε : EndPlacement X W M)
    (a : L → Bool → X) (ha : Function.Injective (Function.uncurry a))
    (hA : ∀ e b, ε.place (a e b) = some (A.ends e b)) (l : List L) (hl : l.Nodup)
    (hl' : ∀ e, e ∈ l) (p : ℕ) :
    HasSmallDim (factorialScale I) A.numWords ((coneTor (l.map fun e => pairCone (a e)) p).obj
      (ε.partModule I F)) := by
  refine ComponentLinks.glueInduction (M := M) (motive := fun W L _ A =>
    ∀ (ε : EndPlacement X W M) (a : L → Bool → X) (_ : Function.Injective (Function.uncurry a))
      (_ : ∀ e b, ε.place (a e b) = some (A.ends e b)) (l : List L) (_ : l.Nodup)
      (_ : ∀ e, e ∈ l), HasSmallDim (factorialScale I) A.numWords
        ((coneTor (l.map fun e => pairCone (a e)) p).obj
        (ε.partModule I F))) ?_ ?_ A ε a ha hA l hl hl'
  · intro W L _ A hred ε a _ _ l _ _
    exact (ε.hasSmallDim_partModule hred.numWords_eq.ge).coneTor _ p
  · intro W L _ A e b i σ y h h' ih ε a ha hA l hl hl'
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hl' e)
    obtain ⟨h2, h3⟩ := List.nodup_cons.1 (List.nodup_middle.1 hl)
    have he : ∀ e' ∈ l₁ ++ l₂, e' ≠ e := fun e' he' => ne_of_mem_of_not_mem he' h2
    obtain ⟨h0, hS⟩ := ε.exists_shortExact_glueHom (I := I) (F := F) ((hA e b).trans (congrArg _ h))
      ((hA e !b).trans (congrArg _ h'))
    obtain ⟨φ⟩ := nonempty_coneTor_iso hS (l₁.map fun e => pairCone (a e))
      (l₂ := l₂.map fun e => pairCone (a e)) (fun v hv => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hv
        exact disjoint_pairCone_ends ha (he e' (List.mem_append_right _ he'))) p
    have h5 := ih (ε.glue ((hA e b).trans (congrArg _ h)) ((hA e !b).trans (congrArg _ h')))
      (fun e' => a e'.1) (ha.comp (Subtype.val_injective.prodMap Function.injective_id))
      (fun e' b' => by
        refine (ite_eq_right fun ⟨b'', h6⟩ => e'.2 (congrArg Prod.fst
          (ha (a₁ := (e, b'')) (a₂ := (e'.1, b')) h6)).symm).trans ?_
        rw [hA]
        rfl)
      ((l₁ ++ l₂).attachWith (· ≠ e) he) (List.Nodup.of_map Subtype.val (by
        rw [List.attachWith_map_subtype_val]
        exact h3)) (fun e' => by
        rw [List.mem_attachWith]
        exact (List.mem_append.1 (hl' e')).elim (List.mem_append_left _) fun h6 =>
          List.mem_append_right _ ((List.mem_cons.1 h6).resolve_left e'.2))
    have h7 : ((l₁ ++ l₂).attachWith (· ≠ e) he).map (fun e' => pairCone (a e'.1)) =
        l₁.map (fun e => pairCone (a e)) ++ l₂.map fun e => pairCone (a e) := by
      rw [← List.map_append]
      refine Eq.trans ?_ (congrArg (List.map _) (List.attachWith_map_subtype_val he))
      rw [List.map_map]
      rfl
    rw [ComponentLinks.numWords_glue, h7] at h5
    rw [List.map_append, List.map_cons]
    exact GrowthScale.IsSmall.mono h5 fun c => (letterDim_congr φ _).le

/-- **The dimension of `Tor_0` for a system of links** without circles. -/
theorem ComponentLinks.letterDim_coneTor_zero (hO : A.IsOpen)
    (ha : Function.Injective (Function.uncurry a))
    (hA : ∀ e b, ε.place (a e b) = some (A.ends e b)) {l : List L} (hl : l.Nodup)
    (hl' : ∀ e, e ∈ l) (c : Finset I) :
    letterDim ((coneTor (l.map fun e => pairCone (a e)) 0).obj (ε.partModule I F)) ⟨c.val⟩ =
      mapWordCount A.numSets A.numWords c.card := by
  have h1 : ⨆ v ∈ l.map fun e => pairCone (a e), LinearMap.range
      (vertexLinear v (ε.partModule I F) ⟨c.val⟩) = A.letterSubRange F c.val := by
    refine Eq.trans (le_antisymm (iSup₂_le fun v hv => ?_) (iSup_le fun e => ?_))
      (iSup_congr fun e => ε.range_vertexLinear_pairCone (hA e false) (hA e true))
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hv
      exact le_iSup (fun e => LinearMap.range (vertexLinear (pairCone (a e)) _ _)) e
    · exact le_iSup₂_of_le (pairCone (a e)) (List.mem_map_of_mem (hl' e)) le_rfl
  refine (TopComb.GraphAsymptotics.letterDim_coneTor_zero _
    (List.pairwise_map.2 (hl.imp (disjoint_pairCone_ends ha))) _).trans ?_
  exact (congrArg (fun S : Submodule F (WordsAndSets.Part W M c.val →₀ F) =>
    finrank F ((WordsAndSets.Part W M c.val →₀ F) ⧸ S)) h1).trans
      (A.finrank_quotient_letterSub F hO c)

end Links

section Cons

variable {G : GrowthScale I} {d : ℕ} {v : ConeDatum X} {l : List (ConeDatum X)}
  (N : LetterModule X I F)

/-- If `Tor` for one more vertex is small, then the cokernel of the vertex map on `Tor_p` is
small. -/
theorem isSmall_finrank_quotient {p : ℕ} [∀ c, FiniteDimensional F (N.obj c)]
    (h : HasSmallDim G d ((coneTor (v :: l) p).obj N)) :
    G.IsSmall d fun c => finrank F (((coneTor l p).obj N).obj ⟨c⟩ ⧸
      LinearMap.range (vertexLinear v ((coneTor l p).obj N) ⟨c⟩)) :=
  GrowthScale.IsSmall.mono h fun c => by
    cases p with
    | zero => exact (letterDim_coneTor_cons_zero l v N _).ge
    | succ p => exact (Nat.le_add_right _ _).trans (letterDim_coneTor_cons_succ l v N _ p).ge

/-- If `Tor` for one more vertex is small, then the kernel of the vertex map on `Tor_p` is small. -/
theorem isSmall_finrank_ker {p : ℕ} [∀ c, FiniteDimensional F (N.obj c)]
    (h : HasSmallDim G d ((coneTor (v :: l) (p + 1)).obj N)) :
    G.IsSmall d fun c =>
      finrank F (LinearMap.ker (vertexLinear v ((coneTor l p).obj N) ⟨c⟩)) :=
  GrowthScale.IsSmall.mono h fun _ =>
    (Nat.le_add_left _ _).trans (letterDim_coneTor_cons_succ l v N _ p).ge

end Cons

end TopComb.GraphAsymptotics

/-! ### Graphs -/

namespace TopComb.Multigraph

open GraphAsymptotics

variable {I : Type} {F : Type u} [Field F] {V E : Type u} [Finite V] [Fintype E]
  (Γ : Multigraph V E) (Q : Set V)

omit [Finite V] [Fintype E] in
/-- **The placement of the ends of the half-edges.** The inner end `(h, false)` and the outer end
`(h, true)` of the half-edge `h` are placed at the two ends of the word of `h`, or both at the
multiset of the vertex of `h`. -/
def starPlacement : EndPlacement ((E × Bool) × Bool) (Γ.StarWord Q) (Γ.StarSet Q) where
  place h := some (Γ.starEnd Q h.1 h.2)
  eq_of_eq h h' := by
    have h1 := eq_of_starEnd_eq (Option.some_injective _ h)
    have h2 := eq_of_starEnd_eq (Option.some_injective _ h')
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

/-- **The cone datum of the midpoint** of the edge `e`: the pair of the outer ends of the two
half-edges. -/
abbrev midpointCone (e : E) : ConeDatum ((E × Bool) × Bool) := pairCone fun b => ((e, b), true)

/-- **The cone datum of two half-edges** at a vertex: the pair of their inner ends. -/
abbrev innerCone (h h' : E × Bool) : ConeDatum ((E × Bool) × Bool) :=
  pairCone fun b => (bif b then h' else h, false)

instance : Finite (Γ.StarWord Q) := inferInstanceAs (Finite {_h : E × Bool // _})

instance : Finite (Γ.StarSet Q) := inferInstanceAs (Finite {_v : V // _})

variable {Γ} (h2 : ∀ v, Γ.degree v ≠ 2) (hV : ∀ v, ∃ e b, Γ.ends e b = v) {l : List E}
  (hl : l.Nodup) (hl' : ∀ e, e ∈ l)
include h2 hV hl hl'

/-- **Growth of `Tor_p` for the midpoints of the edges**, Lemma 6.7 of arXiv:2510.00201: the
exponent is `Λ^Q`. -/
theorem hasSmallDim_coneTor_star (p : ℕ) : HasSmallDim (factorialScale I) (Γ.numInessential Q)
    ((coneTor (l.map midpointCone) p).obj ((Γ.starPlacement Q).partModule I F)) := by
  rw [← numWords_starLinks h2 hV]
  exact (Γ.starLinks Q).hasSmallDim_coneTor _ (fun e b => ((e, b), true))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ => rfl) l hl hl' p

/-- **The dimension of `Tor_0` for the midpoints of the edges** is `mapWordCount E^Q Λ^Q k` for a
set of `k` labels. -/
theorem letterDim_coneTor_star_zero (c : Finset I) :
    letterDim ((coneTor (l.map midpointCone) 0).obj ((Γ.starPlacement Q).partModule I F)) ⟨c.val⟩ =
      mapWordCount (Γ.numEssential Q) (Γ.numInessential Q) c.card := by
  rw [← numWords_starLinks h2 hV, ← numSets_starLinks h2 hV]
  exact ComponentLinks.letterDim_coneTor_zero (a := fun e b => ((e, b), true)) isOpen_starLinks
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ => rfl) hl hl' c

omit h2 hV in
/-- **Growth of `Tor_p` for one more pair of half-edges.** The exponent is the number of the classes
without a multiset for the links with one more link between the two half-edges. -/
theorem hasSmallDim_coneTor_starLinksAt {h h' : E × Bool} (hne : h ≠ h') (p : ℕ) :
    HasSmallDim (factorialScale I) (Γ.starLinksAt Q h h' hne).numWords
      ((coneTor (innerCone h h' :: l.map midpointCone) p).obj
        ((Γ.starPlacement Q).partModule I F)) := by
  have h1 := (Γ.starLinksAt Q h h' hne).hasSmallDim_coneTor (I := I) (F := F) (Γ.starPlacement Q)
    (fun e b => e.elim (bif b then h' else h, false) fun e => ((e, b), true)) ?_ ?_
    (none :: l.map some) ?_ ?_ p
  · rw [List.map_cons, List.map_map] at h1
    exact h1
  · rintro ⟨_ | e, b⟩ ⟨_ | e', b'⟩ h3
    · cases b <;> cases b' <;> simp_all [Function.uncurry, eq_comm]
    · cases congrArg Prod.snd h3
    · cases congrArg Prod.snd h3
    · cases h3
      rfl
  · rintro (_ | e) b
    · exact congrArg some (starLinksAt_ends_none hne b).symm
    · rfl
  · exact List.nodup_cons.2 ⟨by simp, hl.map (Option.some_injective _)⟩
  · rintro (_ | e)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hl' e))

variable {Q} {Q' : Set V} (hQ : Q' ⊆ Q) {h h' : E × Bool} (hne : h'.1 ≠ h.1)
  (hi : Γ.IsIntervalEdge Q h.1) (p : ℕ)
include hQ hne hi

/-- `Tor_p` for the midpoints and one more pair of half-edges of different edges has an exponent
smaller than `Λ^Q`, if the edge of the first half-edge is a component without a vertex of degree at
least three of the graph exploded at `Q`. -/
theorem hasSmallDim_coneTor_innerCone : HasSmallDim (factorialScale I) (Γ.numInessential Q - 1)
    ((coneTor (innerCone h h' :: l.map midpointCone) p).obj
      ((Γ.starPlacement Q').partModule I F)) :=
  GrowthScale.IsSmall.of_le (hasSmallDim_coneTor_starLinksAt Q' hl hl'
    (fun h1 => hne (congrArg Prod.fst h1.symm)) p)
      (Nat.le_sub_one_of_lt (numWords_starLinksAt_lt h2 hV hQ hne hi))

/-- **The cokernel of the difference of the actions of two half-edges** on `Tor_p` is small with the
exponent `Λ^Q - 1`. -/
theorem isSmall_finrank_quotient_star : IsSmall (Γ.numInessential Q - 1) fun c : Finset I =>
    finrank F (((coneTor (l.map midpointCone) p).obj
      ((Γ.starPlacement Q').partModule I F)).obj ⟨c.val⟩ ⧸ LinearMap.range (vertexLinear
        (innerCone h h') ((coneTor (l.map midpointCone) p).obj
          ((Γ.starPlacement Q').partModule I F)) ⟨c.val⟩)) :=
  isSmall_factorialScale_iff.1 <| isSmall_finrank_quotient _
    (hasSmallDim_coneTor_innerCone h2 hV hl hl' hQ hne hi p)

/-- **The kernel of the difference of the actions of two half-edges** on `Tor_p` is small with the
exponent `Λ^Q - 1`. -/
theorem isSmall_finrank_ker_star : IsSmall (Γ.numInessential Q - 1) fun c : Finset I =>
    finrank F (LinearMap.ker (vertexLinear (innerCone h h') ((coneTor (l.map midpointCone) p).obj
      ((Γ.starPlacement Q').partModule I F)) ⟨c.val⟩)) :=
  isSmall_factorialScale_iff.1 <| isSmall_finrank_ker _
    (hasSmallDim_coneTor_innerCone h2 hV hl hl' hQ hne hi (p + 1))

end TopComb.Multigraph
