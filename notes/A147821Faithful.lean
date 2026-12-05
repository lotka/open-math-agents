import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.RingTheory.PowerSeries.WellKnown

/-
Faithful machine-checked proof of the two formulas in OEIS A147821.
Source: https://oeis.org/A147821
The old site statement takes Kotesovec's published polynomial as the definition
of the sequence. This version counts sets of five compatible comparisons and
derives both of Barker's formulas from that counting definition.

The source-sets recurrence is classical (Rodionov 1992, DOI
10.1016/0012-365X(92)90155-9; see also Gessel, Lemma 1, Counting Acyclic
Digraphs by Sources and Sinks). This is a faithful formalization of the
enumeration, not a claim of novel mathematics.

Prior project work: @bdharris26 in issue #163923 independently gave the paper
enumeration (including the same five-edge counts), Lean proofs of the support
formula and symbolic generating function, and checked arithmetic tables. Their
posted formal statement did not equate those tables to the actual graph counts.
The extra Lean bridge here proves the source-counting recurrence on finite edge
sets, identifies its outputs with those counts, and proves Barker's explicit
numerator from them. This is not a claim of first publication or first credit.
https://github.com/lefttosolve2/open-math-agents/issues/163923
-/

/-! ## Faithful counting definitions and the target -/

namespace OMA.S_oeis_a147821_corrected

/-- The comparisons are simultaneously satisfiable. Equal ranks for incomparable
vertices may be broken by the vertex labels to obtain a strict linear order. -/
def Consistent {V : Type*} (E : Finset (V × V)) : Prop :=
  ∃ rank : V → ℕ, ∀ e ∈ E, rank e.1 < rank e.2

/-- Count the sets of five compatible irreflexive order constraints, not a prior formula. -/
noncomputable def a (n : ℕ) : ℤ :=
  (Nat.card { E : Finset (Fin n × Fin n) // E.card = 5 ∧ Consistent E } : ℤ)

/-- A univariate series, expressed over the single variable `Unit`. -/
noncomputable def series : MvPowerSeries Unit ℤ :=
  fun d => a (d ())

noncomputable def X : MvPowerSeries Unit ℤ := MvPowerSeries.X ()

/-- Barker's two original claims. This specifies the new target, not a proof of it. -/
def correctedTarget : Prop :=
  series * (1 - X)^11 =
    12 * X^4 * (9 + 416 * X + 1826 * X^2 + 46 * X^3 + 291 * X^4 - 78 * X^5 + 10 * X^6) ∧
  ∀ n : ℕ, 12 < n →
    a n = 11 * a (n-1) - 55 * a (n-2) + 165 * a (n-3) - 330 * a (n-4) +
      462 * a (n-5) - 462 * a (n-6) + 330 * a (n-7) - 165 * a (n-8) +
      55 * a (n-9) - 11 * a (n-10) + a (n-11)

end OMA.S_oeis_a147821_corrected

/-! ## Exact finite arithmetic certificate -/

namespace A147821.Certificate

def step (rows : List (List ℤ)) (n k : ℕ) : ℤ :=
  ((List.range n).map (fun i =>
      let s := i + 1
      (-1 : ℤ) ^ i * (n.choose s : ℤ) *
        (((List.range (k+1)).map (fun j =>
          ((s * (n-s)).choose j : ℤ) *
            ((rows[n-s]?.getD [])[k-j]?.getD 0))).sum))).sum

def rows : ℕ → List (List ℤ)
  | 0 => [[1, 0, 0, 0, 0, 0]]
  | n+1 =>
    let prev := rows n
    prev ++ [(List.range 6).map (step prev (n+1))]

def supportCount (tab : List (List ℤ)) (m : ℕ) : ℤ :=
  ((List.range (m+1)).map (fun i =>
    (-1 : ℤ)^i * (m.choose i : ℤ) * ((tab[m-i]?.getD [])[5]?.getD 0))).sum

def supports : List ℤ := (List.range 11).map (supportCount (rows 10))

def coeffs (cs : List ℤ) : List ℤ :=
  (List.range 11).map fun d =>
    ((List.range (d+1)).map (fun m =>
      (-1 : ℤ)^(d-m) * (cs[m]?.getD 0) * ((10-m).choose (d-m) : ℤ))).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem rows_eq : rows 10 =
  [[1, 0, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0],
   [1, 2, 0, 0, 0, 0],
   [1, 6, 12, 6, 0, 0],
   [1, 12, 60, 152, 186, 108],
   [1, 20, 180, 940, 3050, 6180],
   [1, 30, 420, 3600, 20790, 83952],
   [1, 42, 840, 10570, 93030, 601944],
   [1, 56, 1512, 26096, 321580, 2991576],
   [1, 72, 2520, 56952, 930636, 11662056],
   [1, 90, 3960, 113280, 2362500, 38167920]] := by
  decide

set_option maxRecDepth 10000 in
theorem supports_eq : supports =
    [0, 0, 0, 0, 108, 5640, 48492, 140280, 188160, 120960, 30240] := by
  unfold supports
  rw [rows_eq]
  decide

set_option maxRecDepth 10000 in
theorem coeffs_eq : coeffs supports =
    [0, 0, 0, 0, 108, 4992, 21912, 552, 3492, -936, 120] := by
  rw [supports_eq]
  decide


end A147821.Certificate

/-! ## Combinatorial decomposition by vertex support -/

namespace OMA.S_oeis_a147821_corrected

def IsSource {V : Type*} (E : Finset (V × V)) (v : V) : Prop :=
  ∀ e ∈ E, e.2 ≠ v

theorem exists_source {V : Type*} [Fintype V] [Nonempty V]
    (E : Finset (V × V)) (hE : Consistent E) : ∃ v, IsSource E v := by
  obtain ⟨rank, hr⟩ := hE
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image (Finset.univ : Finset V) rank Finset.univ_nonempty
  refine ⟨v, ?_⟩
  intro e he hv'
  have hr' := hr e he
  have hmin := hv e.1 (Finset.mem_univ _)
  rw [hv'] at hr'
  omega

def support {V : Type*} [DecidableEq V] (E : Finset (V × V)) : Finset V :=
  (E.image Prod.fst) ∪ (E.image Prod.snd)

theorem support_card_le {V : Type*} [DecidableEq V] (E : Finset (V × V)) :
    (support E).card ≤ 2 * E.card := by
  unfold support
  have h := Finset.card_union_le (E.image Prod.fst) (E.image Prod.snd)
  have h₁ : (E.image Prod.fst).card ≤ E.card := Finset.card_image_le
  have h₂ : (E.image Prod.snd).card ≤ E.card := Finset.card_image_le
  omega

theorem consistent_map_iff {V W : Type*} (σ : V ≃ W) (E : Finset (V × V)) :
    Consistent (E.map (Equiv.prodCongr σ σ).toEmbedding) ↔ Consistent E := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r ∘ σ, ?_⟩
    intro e he
    exact hr _ (Finset.mem_map.mpr ⟨e, he, rfl⟩)
  · rintro ⟨r, hr⟩
    refine ⟨r ∘ σ.symm, ?_⟩
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    simpa using hr e' he'


theorem consistent_embedding_iff {V W : Type*} (f : V ↪ W) (E : Finset (V × V)) :
    Consistent (E.map (f.prodMap f)) ↔ Consistent E := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r ∘ f, ?_⟩
    intro e he
    exact hr _ (Finset.mem_map.mpr ⟨e, he, rfl⟩)
  · rintro ⟨r, hr⟩
    refine ⟨Function.extend f r (fun _ => 0), ?_⟩
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    change Function.extend f r _ (f e'.1) < Function.extend f r _ (f e'.2)
    simpa only [f.injective.extend_apply] using hr e' he'

theorem mem_support_iff {V : Type*} [DecidableEq V] {E : Finset (V × V)} {v : V} :
    v ∈ support E ↔ ∃ e ∈ E, e.1 = v ∨ e.2 = v := by
  simp only [support, Finset.mem_union, Finset.mem_image]
  aesop

theorem support_map {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (E : Finset (V × V)) :
    support (E.map (f.prodMap f)) = (support E).map f := by
  ext w
  simp only [mem_support_iff, Finset.mem_map]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, he⟩
    change f e'.1 = w ∨ f e'.2 = w at he
    rcases he with he | he
    · exact ⟨e'.1, ⟨e', he', Or.inl rfl⟩, he⟩
    · exact ⟨e'.2, ⟨e', he', Or.inr rfl⟩, he⟩
  · rintro ⟨v, ⟨e, he, hv⟩, rfl⟩
    refine ⟨f.prodMap f e, ⟨e, he, rfl⟩, ?_⟩
    change f e.1 = f v ∨ f e.2 = f v
    exact hv.imp (congrArg f) (congrArg f)


abbrev Good (V : Type*) (k : ℕ) :=
  {E : Finset (V × V) // E.card = k ∧ Consistent E}

abbrev Fiber {V : Type*} [DecidableEq V] (k : ℕ) (S : Finset V) :=
  {E : Good V k // support E.1 = S}

noncomputable def fiberEquiv {V : Type*} [DecidableEq V] (k : ℕ) (S : Finset V) :
    Fiber k (Finset.univ : Finset {v // v ∈ S}) ≃ Fiber k S := by
  classical
  let f : {v // v ∈ S} ↪ V := Function.Embedding.subtype _
  have hf : (Finset.univ : Finset {v // v ∈ S}).map f = S := by
    ext v
    constructor
    · intro hv
      obtain ⟨v', -, rfl⟩ := Finset.mem_map.mp hv
      exact v'.2
    · intro hv
      exact Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
  let F : Fiber k (Finset.univ : Finset {v // v ∈ S}) → Fiber k S := fun E =>
    ⟨⟨E.1.1.map (f.prodMap f),
        by simpa only [Finset.card_map] using E.1.2.1,
        (consistent_embedding_iff f E.1.1).mpr E.1.2.2⟩,
      by rw [support_map, E.2, hf]⟩
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro E E' h
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.map_injective (f.prodMap f) (congrArg (fun z : Fiber k S => z.1.1) h)
  · rintro ⟨⟨E, hcard, hcons⟩, hsupport⟩
    let p : V × V → Prop := fun e => e.1 ∈ S ∧ e.2 ∈ S
    let tau : {e // p e} ≃ ({v // v ∈ S} × {v // v ∈ S}) := Equiv.subtypeProdEquivProd
    let E' := (E.subtype p).map tau.toEmbedding
    have hmap : E'.map (f.prodMap f) = E := by
      unfold E'
      rw [Finset.map_map]
      change (E.subtype p).map (Function.Embedding.subtype p) = E
      apply Finset.subtype_map_of_mem
      intro e he
      change support E = S at hsupport
      exact ⟨hsupport ▸ mem_support_iff.mpr ⟨e, he, Or.inl rfl⟩,
        hsupport ▸ mem_support_iff.mpr ⟨e, he, Or.inr rfl⟩⟩
    have hc' : E'.card = k := by rw [← Finset.card_map (f.prodMap f), hmap, hcard]
    have hcons' : Consistent E' := by
      rw [← consistent_embedding_iff f, hmap]
      exact hcons
    have hs' : support E' = Finset.univ := by
      apply Finset.map_injective f
      rw [← support_map, hmap, hf]
      exact hsupport
    refine ⟨⟨⟨E', hc', hcons'⟩, hs'⟩, ?_⟩
    exact Subtype.ext (Subtype.ext hmap)



noncomputable def mapFullFiber {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (σ : X ≃ Y) {k : ℕ} (E : Fiber k (Finset.univ : Finset X)) :
    Fiber k (Finset.univ : Finset Y) :=
  ⟨⟨E.1.1.map (σ.toEmbedding.prodMap σ.toEmbedding),
    by simpa only [Finset.card_map] using E.1.2.1,
    (consistent_embedding_iff _ _).mpr E.1.2.2⟩,
    by rw [support_map, E.2, Finset.map_univ_equiv]⟩

private theorem mapFullFiber_comp {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (σ : X ≃ Y) {k : ℕ} (E : Fiber k (Finset.univ : Finset X)) :
    mapFullFiber σ.symm (mapFullFiber σ E) = E := by
  apply Subtype.ext
  apply Subtype.ext
  dsimp [mapFullFiber]
  rw [Finset.map_map]
  have he :
    (σ.toEmbedding.prodMap σ.toEmbedding).trans
      (σ.symm.toEmbedding.prodMap σ.symm.toEmbedding) = Function.Embedding.refl (X × X) := by
    ext x <;> simp
  rw [he, Finset.map_refl]

noncomputable def relabel {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (σ : V ≃ W) (k : ℕ) :
    Fiber k (Finset.univ : Finset V) ≃ Fiber k (Finset.univ : Finset W) :=
  ⟨mapFullFiber σ, mapFullFiber σ.symm, mapFullFiber_comp σ,
    by intro E; simpa only [Equiv.symm_symm] using mapFullFiber_comp σ.symm E⟩

noncomputable def fullCount (m k : ℕ) : ℕ :=
  Nat.card (Fiber k (Finset.univ : Finset (Fin m)))

theorem fiber_card_eq {V : Type*} [DecidableEq V] (k : ℕ) (S : Finset V) :
    Nat.card (Fiber k S) = fullCount S.card k := by
  let σ : {v // v ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  exact Nat.card_congr ((fiberEquiv k S).symm.trans (relabel σ k))

theorem count_sum_support {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    Nat.card (Good V k) = ∑ S : Finset V, fullCount S.card k := by
  classical
  let : Fintype (Good V k) := Fintype.ofFinite _
  let (S : Finset V) : Fintype (Fiber k S) := Fintype.ofFinite _
  have h : (Σ S : Finset V, Fiber k S) ≃ Good V k :=
    Equiv.sigmaFiberEquiv (fun E : Good V k => support E.1)
  rw [← Nat.card_congr h, Nat.card_eq_fintype_card, Fintype.card_sigma]
  congr 1
  ext S
  rw [← Nat.card_eq_fintype_card, fiber_card_eq]

theorem fullCount_eq_zero {m k : ℕ} (h : 2 * k < m) : fullCount m k = 0 := by
  let : IsEmpty (Fiber k (Finset.univ : Finset (Fin m))) := ⟨fun E => by
    have hh := support_card_le E.1.1
    rw [E.2, Finset.card_univ, Fintype.card_fin, E.1.2.1] at hh
    omega⟩
  exact Nat.card_of_isEmpty


open scoped BigOperators

theorem count_binomial_support (n k : ℕ) :
    Nat.card (Good (Fin n) k) = ∑ m ∈ Finset.range (2*k+1), n.choose m * fullCount m k := by
  classical
  let N := max n (2*k)
  have h : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), S.card ∈ Finset.range (N+1) := by
    intro S _
    have hb := Finset.card_le_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at hb
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb.trans (le_max_left _ _)))
  calc
    _ = ∑ m ∈ Finset.range (N+1), ∑ _S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => S.card = m), fullCount m k := by
      rw [count_sum_support, Finset.sum_fiberwise_of_maps_to' h]
    _ = ∑ m ∈ Finset.range (N+1), n.choose m * fullCount m k := by
      apply Finset.sum_congr rfl
      intro m _
      have hset : ((Finset.univ : Finset (Finset (Fin n))).filter
          (fun S => S.card = m)) = (Finset.univ : Finset (Fin n)).powersetCard m := by
        ext S
        simp
      rw [hset, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
      rfl
    _ = _ := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))
      · intro m _ hm
        have hh : 2*k < m := by
          simp only [Finset.mem_range, not_lt] at hm
          omega
        rw [fullCount_eq_zero hh, mul_zero]


end OMA.S_oeis_a147821_corrected

/-! ## Combinatorial decomposition by specified sources -/

namespace OMA.S_oeis_a147821_corrected

open Function

abbrev Outside {V : Type*} (S : Finset V) := {v : V // v ∉ S}
abbrev Inside {V : Type*} (S : Finset V) := {v : V // v ∈ S}

private def embeds {V : Type*} (p q : V → Prop) :
    {v // p v} × {v // q v} ↪ V × V :=
  (Embedding.subtype p).prodMap (Embedding.subtype q)

private def crossEmb {V : Type*} (S : Finset V) : Inside S × Outside S ↪ V × V :=
  embeds (· ∈ S) (· ∉ S)

private def outsideEmb {V : Type*} (S : Finset V) : Outside S × Outside S ↪ V × V :=
  embeds (· ∉ S) (· ∉ S)

private def induce {V : Type*} (p q : V → Prop) [DecidablePred p] [DecidablePred q]
    (E : Finset (V × V)) : Finset ({v // p v} × {v // q v}) :=
  (E.subtype fun e => p e.1 ∧ q e.2).map Equiv.subtypeProdEquivProd.toEmbedding

private theorem induced_map {V : Type*} (p q : V → Prop) [DecidablePred p] [DecidablePred q]
    (E : Finset (V × V)) :
    (induce p q E).map (embeds p q) = E.filter (fun e => p e.1 ∧ q e.2) := by
  unfold induce
  rw [Finset.map_map]
  exact Finset.subtype_map _

theorem consistent_of_subset {V : Type*} {E E' : Finset (V × V)}
    (hsub : E ⊆ E') (h' : Consistent E') : Consistent E := by
  obtain ⟨rank, hr⟩ := h'
  exact ⟨rank, fun e he => hr e (hsub he)⟩

abbrev WithSources {V : Type*} (S : Finset V) (k : ℕ) :=
  {E : Good V k // ∀ v ∈ S, IsSource E.1 v}

@[ext] structure Parts {V : Type*} (S : Finset V) (k : ℕ) where
  cross : Finset (Inside S × Outside S)
  outside : Finset (Outside S × Outside S)
  card_add : cross.card + outside.card = k
  outsideConsistent : Consistent outside

private def unionParts {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ} (P : Parts S k) :
    Finset (V × V) :=
  P.cross.map (crossEmb S) ∪ P.outside.map (outsideEmb S)

private theorem disjoint_parts {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ}
    (P : Parts S k) : Disjoint (P.cross.map (crossEmb S)) (P.outside.map (outsideEmb S)) := by
  apply Finset.disjoint_left.mpr
  rintro e he₁ he₂
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he₁
  obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp he₂
  have hfst : y.1.1 = x.1.1 := congrArg Prod.fst hyx
  exact y.1.2 (hfst ▸ x.1.2)

private theorem union_consistent {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ}
    (P : Parts S k) : Consistent (unionParts P) := by
  obtain ⟨r,hr⟩ := P.outsideConsistent
  let rank : V → ℕ := fun v => if hv : v ∈ S then 0 else r ⟨v,hv⟩ + 1
  refine ⟨rank, ?_⟩
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    change rank x.1.1 < rank x.2.1
    simp [rank, x.1.2, x.2.2]
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    change rank x.1.1 < rank x.2.1
    simpa [rank, x.1.2, x.2.2] using hr x hx

private def combine {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ} (P : Parts S k) :
    WithSources S k := by
  refine ⟨⟨unionParts P, ?_, union_consistent P⟩, ?_⟩
  · unfold unionParts
    rw [Finset.card_union_of_disjoint (disjoint_parts P), Finset.card_map, Finset.card_map]
    exact P.card_add
  · intro v hv e he heq
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      change x.2.1 = v at heq
      exact x.2.2 (heq.symm ▸ hv)
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      change x.2.1 = v at heq
      exact x.2.2 (heq.symm ▸ hv)

private theorem split_filter {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ}
    (E : WithSources S k) :
    E.1.1.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S) ∪
      E.1.1.filter (fun e => e.1 ∉ S ∧ e.2 ∉ S) = E.1.1 := by
  ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    have h₂ : e.2 ∉ S := fun h => (E.2 e.2 h) e he rfl
    by_cases h₁ : e.1 ∈ S
    · exact Or.inl ⟨he,h₁,h₂⟩
    · exact Or.inr ⟨he,h₁,h₂⟩

private def separate {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ}
    (E : WithSources S k) : Parts S k := by
  let C := induce (· ∈ S) (· ∉ S) E.1.1
  let D := induce (· ∉ S) (· ∉ S) E.1.1
  have hC : C.map (crossEmb S) = E.1.1.filter (fun e => e.1 ∈ S ∧ e.2 ∉ S) :=
    induced_map _ _ _
  have hD : D.map (outsideEmb S) = E.1.1.filter (fun e => e.1 ∉ S ∧ e.2 ∉ S) :=
    induced_map _ _ _
  have hcon : Consistent D := (consistent_embedding_iff _ _).mp (by
    change Consistent (D.map (outsideEmb S))
    rw [hD]
    exact consistent_of_subset (Finset.filter_subset _ _) E.1.2.2)
  have hcard : C.card + D.card = k := by
    let P : Parts S (C.card + D.card) := ⟨C,D,rfl,hcon⟩
    rw [← Finset.card_map (s := C) (crossEmb S), ← Finset.card_map (s := D) (outsideEmb S),
      ← Finset.card_union_of_disjoint (disjoint_parts P), hC,hD,split_filter]
    exact E.1.2.1
  exact ⟨C,D,hcard,hcon⟩

private theorem combine_separate {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ}
    (E : WithSources S k) : combine (separate E) = E := by
  apply Subtype.ext
  apply Subtype.ext
  change (induce (· ∈ S) (· ∉ S) E.1.1).map (crossEmb S) ∪
    (induce (· ∉ S) (· ∉ S) E.1.1).map (outsideEmb S) = E.1.1
  rw [crossEmb, outsideEmb, induced_map, induced_map, split_filter E]

private theorem cross_filter {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ}
    (P : Parts S k) :
    (unionParts P).filter (fun e => e.1 ∈ S ∧ e.2 ∉ S) = P.cross.map (crossEmb S) := by
  ext e
  simp only [Finset.mem_filter, unionParts, Finset.mem_union]
  constructor
  · rintro ⟨he | he, h₁, h₂⟩
    · exact he
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
      exact False.elim (x.1.2 h₁)
  · intro he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
    exact ⟨Or.inl (Finset.mem_map.mpr ⟨x,hx,rfl⟩),x.1.2,x.2.2⟩

private theorem outside_filter {V : Type*} [DecidableEq V] {S : Finset V} {k : ℕ}
    (P : Parts S k) :
    (unionParts P).filter (fun e => e.1 ∉ S ∧ e.2 ∉ S) = P.outside.map (outsideEmb S) := by
  ext e
  simp only [Finset.mem_filter, unionParts, Finset.mem_union]
  constructor
  · rintro ⟨he | he, h₁, h₂⟩
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
      exact False.elim (h₁ x.1.2)
    · exact he
  · intro he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp he
    exact ⟨Or.inr (Finset.mem_map.mpr ⟨x,hx,rfl⟩),x.1.2,x.2.2⟩

/-- Graphs with a designated source set split into arbitrary outgoing arcs and an
arbitrary consistent induced graph on the remaining vertices. -/
def sourceParts {V : Type*} [DecidableEq V] (S : Finset V) (k : ℕ) :
    WithSources S k ≃ Parts S k where
  toFun := separate
  invFun := combine
  left_inv := combine_separate
  right_inv P := by
    apply Parts.ext
    · apply Finset.map_injective (crossEmb S)
      change (induce (· ∈ S) (· ∉ S) (unionParts P)).map (crossEmb S) = _
      rw [crossEmb, induced_map, ← crossEmb, cross_filter P]
    · apply Finset.map_injective (outsideEmb S)
      change (induce (· ∉ S) (· ∉ S) (unionParts P)).map (outsideEmb S) = _
      rw [outsideEmb, induced_map, ← outsideEmb, outside_filter P]


private abbrev CrossOfSize {V : Type*} (S : Finset V) (j : ℕ) :=
  {C : Finset (Inside S × Outside S) // C.card = j}

private abbrev CountedParts {V : Type*} (S : Finset V) (k : ℕ) :=
  Σ j : Fin (k+1), CrossOfSize S j.val × Good (Outside S) (k-j.val)

private def partsGraded {V : Type*} (S : Finset V) (k : ℕ) :
    Parts S k ≃ CountedParts S k where
  toFun P :=
    ⟨⟨P.cross.card, by have := P.card_add; omega⟩,
      ⟨P.cross,rfl⟩, ⟨P.outside,by change P.outside.card = k-P.cross.card; have := P.card_add; omega,P.outsideConsistent⟩⟩
  invFun P :=
    ⟨P.2.1.1,P.2.2.1,by have := P.1.isLt; rw [P.2.1.2,P.2.2.2.1]; omega,P.2.2.2.2⟩
  left_inv P := by ext <;> rfl
  right_inv P := by
    rcases P with ⟨⟨j,hj⟩,⟨C,hC⟩,⟨D,hD,hcon⟩⟩
    change C.card = j at hC
    dsimp
    subst j
    rfl

open scoped BigOperators

theorem card_source_parts {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (k : ℕ) :
    Nat.card (WithSources S k) =
      ∑ j : Fin (k+1),
        (S.card * ((Fintype.card V)-S.card)).choose j.val * Nat.card (Good (Outside S) (k-j.val)) := by
  classical
  let (j : Fin (k+1)) : Fintype (Good (Outside S) (k-j.val)) := Fintype.ofFinite _
  rw [Nat.card_congr ((sourceParts S k).trans (partsGraded S k)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.card_prod, Fintype.card_finset_len, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_subtype_compl, Fintype.card_coe, Nat.card_eq_fintype_card]

end OMA.S_oeis_a147821_corrected

/-! ## Edge-refined inclusion–exclusion for genuine DAG counts -/

namespace OMA.S_oeis_a147821_corrected
open scoped BigOperators

theorem source_alternating {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (k : ℕ) :
    (Nat.card (Good V k) : ℤ) =
      ∑ S ∈ (Finset.univ : Finset V).powerset.filter (·.Nonempty),
        (-1 : ℤ)^(S.card+1) * (Nat.card (WithSources S k) : ℤ) := by
  classical
  let : Fintype (Good V k) := Fintype.ofFinite _
  let Z : V → Finset (Good V k) := fun v => Finset.univ.filter (fun E => IsSource E.1 v)
  have hU : Finset.univ.biUnion Z = Finset.univ := by
    ext E
    obtain ⟨v,hv⟩ := exists_source E.1 E.2.2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, Z,
      Finset.mem_filter]
    exact ⟨v,hv⟩
  have hInter (S : Finset V) (hS : S.Nonempty) :
      (S.inf' hS Z).card = Nat.card (WithSources S k) := by
    let : Fintype (WithSources S k) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext E
    simp [Finset.mem_inf', Z]
  calc
    _ = ((Finset.univ.biUnion Z).card : ℤ) := by rw [hU,Nat.card_eq_fintype_card]; rfl
    _ = ∑ t : (Finset.univ : Finset V).powerset.filter (·.Nonempty),
        (-1 : ℤ)^(t.1.card+1) * (t.1.inf' (Finset.mem_filter.1 t.2).2 Z).card :=
      Finset.inclusion_exclusion_card_biUnion _ Z
    _ = _ := by
      rw [← Finset.sum_attach ((Finset.univ : Finset V).powerset.filter (·.Nonempty))
        (fun S => (-1 : ℤ)^(S.card+1) * (Nat.card (WithSources S k) : ℤ))]
      apply Finset.sum_congr rfl
      intro S _
      rw [hInter]

private def mapGood {V W : Type*} (f : V ↪ W) {k : ℕ} (E : Good V k) : Good W k :=
  ⟨E.1.map (f.prodMap f), by rw [Finset.card_map]; exact E.2.1,
    (consistent_embedding_iff _ _).mpr E.2.2⟩

private theorem mapGood_comp {V W : Type*} (σ : V ≃ W) {k : ℕ} (E : Good V k) :
    mapGood σ.symm.toEmbedding (mapGood σ.toEmbedding E) = E := by
  apply Subtype.ext
  dsimp [mapGood]
  rw [Finset.map_map]
  have he :
    (σ.toEmbedding.prodMap σ.toEmbedding).trans (σ.symm.toEmbedding.prodMap σ.symm.toEmbedding) =
      Function.Embedding.refl (V × V) := by ext <;> simp
  rw [he,Finset.map_refl]

theorem card_good_equiv {V W : Type*} (σ : V ≃ W) (k : ℕ) :
    Nat.card (Good V k) = Nat.card (Good W k) :=
  Nat.card_congr
    ⟨mapGood σ.toEmbedding, mapGood σ.symm.toEmbedding, mapGood_comp σ,
      by intro E; simpa only [Equiv.symm_symm] using mapGood_comp σ.symm E⟩

noncomputable def dagCount (n k : ℕ) : ℕ := Nat.card (Good (Fin n) k)

private theorem outside_card {n : ℕ} (S : Finset (Fin n)) :
    Fintype.card (Outside S) = n-S.card := by
  rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]

private theorem card_sources_fin {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    (Nat.card (WithSources S k) : ℤ) =
      ∑ j ∈ Finset.range (k+1), (((S.card * (n-S.card)).choose j : ℕ) : ℤ) * dagCount (n-S.card) (k-j) := by
  classical
  rw [card_source_parts,Fintype.card_fin]
  push_cast
  conv_rhs => rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  rw [card_good_equiv (Fintype.equivFinOfCardEq (outside_card S))]
  rfl

/-- The edge-refined DAG recurrence, with no hypothesis about a purported formula for DAG counts. -/
theorem dag_rec (n k : ℕ) (hn : 0 < n) :
    (dagCount n k : ℤ) = ∑ i ∈ Finset.range n,
      (-1 : ℤ)^i * (n.choose (i+1) : ℤ) *
        ∑ j ∈ Finset.range (k+1),
          (((i+1)*(n-(i+1))).choose j : ℤ) * dagCount (n-(i+1)) (k-j) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let all := (Finset.univ : Finset (Fin n)).powerset.filter (·.Nonempty)
  let f (i : ℕ) : ℤ := (-1 : ℤ)^i * ∑ j ∈ Finset.range (k+1),
    (((i+1)*(n-(i+1))).choose j : ℤ) * dagCount (n-(i+1)) (k-j)
  have hall (S : Finset (Fin n)) (hS : S ∈ all) : 0 < S.card :=
    Finset.card_pos.mpr (Finset.mem_filter.mp hS).2
  have hmap : ∀ S ∈ all, S.card - 1 ∈ Finset.range n := by
    intro S hS
    have hp := hall S hS
    have hb := Finset.card_le_univ S
    rw [Fintype.card_fin] at hb
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ S ∈ all, (-1 : ℤ)^(S.card+1) * (Nat.card (WithSources S k) : ℤ) := source_alternating k
    _ = ∑ S ∈ all, f (S.card - 1) := by
      apply Finset.sum_congr rfl
      intro S hS
      have hpos := hall S hS
      have hidx : S.card - 1 + 1 = S.card := by omega
      have hexp : S.card + 1 = (S.card - 1) + 2 := by omega
      rw [card_sources_fin]
      conv_lhs => rw [hexp, pow_add]
      simp [f, hidx]
    _ = ∑ i ∈ Finset.range n, ∑ _S ∈ all.filter (fun S => S.card - 1 = i), f i :=
      (Finset.sum_fiberwise_of_maps_to' hmap f).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have heq : all.filter (fun S => S.card - 1 = i) = Finset.univ.powersetCard (i+1) := by
        ext S
        have p : S.Nonempty ↔ 0 < S.card := Finset.card_pos.symm
        simp only [all,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard,
          Finset.subset_univ,true_and,p]
        omega
      rw [heq,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      simp [f,mul_assoc,mul_left_comm]

end OMA.S_oeis_a147821_corrected

/-! ## The finite certificate computes the genuine counts -/

namespace OMA.S_oeis_a147821_corrected
open scoped BigOperators

private def expected (n k : ℕ) : ℤ :=
  ((A147821.Certificate.rows 10)[n]?.getD [])[k]?.getD 0

def expectedC (n : ℕ) : ℤ := (A147821.Certificate.supports[n]?).getD 0

theorem dag_zero (k : ℕ) : (dagCount 0 k : ℤ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl]
    let : Subsingleton (Good (Fin 0) 0) := ⟨fun X Y =>
      Subtype.ext ((Finset.eq_empty_of_isEmpty X.1).trans (Finset.eq_empty_of_isEmpty Y.1).symm)⟩
    let : Nonempty (Good (Fin 0) 0) := ⟨⟨∅,rfl,⟨fun _ => 0, by simp⟩⟩⟩
    change (Nat.card (Good (Fin 0) 0) : ℤ) = 1
    rw [Nat.card_unique]
    rfl
  · rw [if_neg hk]
    let : IsEmpty (Good (Fin 0) k) := ⟨fun E => by
      have h := E.2.1
      rw [Finset.eq_empty_of_isEmpty E.1,Finset.card_empty] at h
      exact hk h.symm⟩
    change (Nat.card (Good (Fin 0) k) : ℤ) = 0
    rw [Nat.card_of_isEmpty]
    rfl

private theorem expected_zero : ∀ k : Fin 6, expected 0 k = if k.val = 0 then 1 else 0 := by
  unfold expected
  rw [A147821.Certificate.rows_eq]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem expected_rec : ∀ (n : Fin 10) (k : Fin 6),
    expected (n.val+1) k.val = ∑ i ∈ Finset.range (n.val+1), (-1 : ℤ)^i * ((n.val+1).choose (i+1) : ℤ) *
      ∑ j ∈ Finset.range (k.val+1), (((i+1)*(n.val+1-(i+1))).choose j : ℤ) *
        expected (n.val+1-(i+1)) (k.val-j) := by
  unfold expected
  rw [A147821.Certificate.rows_eq]
  decide

theorem count_computes (n k : ℕ) (hn : n ≤ 10) (hk : k ≤ 5) :
    (dagCount n k : ℤ) = expected n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    cases n with
    | zero => exact (dag_zero k).trans (expected_zero ⟨k,by omega⟩).symm
    | succ n =>
      rw [dag_rec _ _ (Nat.succ_pos n)]
      have he := expected_rec ⟨n,by omega⟩ ⟨k,by omega⟩
      change expected (n+1) k = _ at he
      rw [he]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact ih (n+1-(i+1)) (by omega) (k-j) (by omega) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem expected_supports : ∀ n : Fin 11,
    expected n.val 5 = ∑ m ∈ Finset.range (n.val+1), (n.val.choose m : ℤ) * expectedC m := by
  unfold expected expectedC
  rw [A147821.Certificate.rows_eq, A147821.Certificate.supports_eq]
  decide

theorem fullCount_computes (n : ℕ) (hn : n ≤ 10) :
    (fullCount n 5 : ℤ) = expectedC n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hleft := count_binomial_support n 5
    have hr : ∑ m ∈ Finset.range 11, n.choose m * fullCount m 5 =
        ∑ m ∈ Finset.range (n+1), n.choose m * fullCount m 5 := by
      symm
      apply Finset.sum_subset
      · apply Finset.range_mono
        omega
      · intro m _ hm
        have hlt : n < m := by
          simp only [Finset.mem_range, not_lt] at hm
          omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    change dagCount n 5 = _ at hleft
    rw [hr] at hleft
    have hleftZ : (dagCount n 5 : ℤ) =
        ∑ m ∈ Finset.range (n+1), (n.choose m : ℤ) * (fullCount m 5 : ℤ) := by
      exact_mod_cast hleft
    rw [count_computes n 5 hn (le_refl 5), Finset.sum_range_succ, Nat.choose_self] at hleftZ
    have hright := expected_supports ⟨n,by omega⟩
    change expected n 5 = ∑ m ∈ Finset.range (n+1), (n.choose m : ℤ) * expectedC m at hright
    rw [Finset.sum_range_succ,Nat.choose_self] at hright
    have hp : ∑ m ∈ Finset.range n, (n.choose m : ℤ) * (fullCount m 5 : ℤ) =
        ∑ m ∈ Finset.range n, (n.choose m : ℤ) * expectedC m := by
      apply Finset.sum_congr rfl
      intro m hm
      have hlt := Finset.mem_range.mp hm
      rw [ih m hlt (by omega)]
    rw [hp] at hleftZ
    simp at hleftZ hright
    omega

theorem formula_binomial (n : ℕ) :
    a n = ∑ m ∈ Finset.range 11, (n.choose m : ℤ) * expectedC m := by
  have h := count_binomial_support n 5
  have hz : a n = ∑ m ∈ Finset.range 11, (n.choose m : ℤ) * (fullCount m 5 : ℤ) := by
    unfold a
    exact_mod_cast h
  rw [hz]
  apply Finset.sum_congr rfl
  intro m hm
  have h := Finset.mem_range.mp hm
  rw [fullCount_computes m (by omega)]

end OMA.S_oeis_a147821_corrected

/-! ## The generating function and the coefficient recurrence -/

namespace OMA.S_oeis_a147821_corrected

open scoped BigOperators
open PowerSeries

local notation "ZPS" => PowerSeries ℤ
local notation "Y" => (PowerSeries.X : ZPS)

private theorem mk_choose (m : ℕ) :
    PowerSeries.mk (fun n => (n.choose m : ℤ)) =
      Y^m * (invOneSubPow ℤ (m+1)).val := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, coeff_X_pow_mul', invOneSubPow_val_succ_eq_mk_add_choose]
  by_cases h : m ≤ n
  · rw [if_pos h, coeff_mk, Nat.add_sub_of_le h]
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]
    rfl

private theorem mk_series :
    PowerSeries.mk a =
      ∑ m ∈ Finset.range 11, (PowerSeries.C (expectedC m) : ZPS) *
        (Y^m * (invOneSubPow ℤ (m+1)).val) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, formula_binomial, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← mk_choose, coeff_C_mul, coeff_mk, mul_comm]

theorem generating :
    PowerSeries.mk a * (1-Y)^11 =
      12 * Y^4 * (9 + 416 * Y + 1826 * Y^2 + 46 * Y^3 + 291 * Y^4 - 78 * Y^5 + 10 * Y^6) := by
  rw [mk_series, Finset.sum_mul]
  calc
    _ = ∑ m ∈ Finset.range 11, (PowerSeries.C (expectedC m) : ZPS) * Y^m * (1-Y)^(10-m) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hm' := Finset.mem_range.mp hm
      have he : (10-m)+(m+1)=11 := by omega
      have hcancel :
          (1-Y)^11 * (invOneSubPow ℤ (m+1)).val = (1-Y)^(10-m) := by
        simpa only [he] using
          (PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow ℤ (10-m) (m+1))
      rw [← hcancel]
      ring
    _ = _ := by
      norm_num [Finset.sum_range_succ, expectedC, A147821.Certificate.supports_eq]
      ring

private theorem coeff_aseries_term (n j : ℕ) (c : ℤ) (h : j ≤ n) :
    PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.C c * Y^j) = a (n-j) * c := by
  rw [PowerSeries.coeff_mul_X_pow', if_pos h, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]

private theorem coeff_C_term_zero (n j : ℕ) (c : ℤ) (h : j < n) :
    PowerSeries.coeff n (PowerSeries.C c * Y^j) = 0 := by
  have h0 : n-j ≠ 0 := by omega
  rw [PowerSeries.coeff_mul_X_pow', if_pos h.le, PowerSeries.coeff_C, if_neg h0]

theorem coefficients_recurrence (n : ℕ) (hn : 12 < n) :
    a n = 11 * a (n-1) - 55 * a (n-2) + 165 * a (n-3) - 330 * a (n-4) +
      462 * a (n-5) - 462 * a (n-6) + 330 * a (n-7) - 165 * a (n-8) +
      55 * a (n-9) - 11 * a (n-10) + a (n-11) := by
  have hl : (1-Y)^11 =
      PowerSeries.C (1 : ℤ) * Y^0 + PowerSeries.C (-11 : ℤ) * Y^1 +
      PowerSeries.C (55 : ℤ) * Y^2 + PowerSeries.C (-165 : ℤ) * Y^3 +
      PowerSeries.C (330 : ℤ) * Y^4 + PowerSeries.C (-462 : ℤ) * Y^5 +
      PowerSeries.C (462 : ℤ) * Y^6 + PowerSeries.C (-330 : ℤ) * Y^7 +
      PowerSeries.C (165 : ℤ) * Y^8 + PowerSeries.C (-55 : ℤ) * Y^9 +
      PowerSeries.C (11 : ℤ) * Y^10 + PowerSeries.C (-1 : ℤ) * Y^11 := by
    (norm_num; ring)
  have hr : 12 * Y^4 * (9 + 416 * Y + 1826 * Y^2 + 46 * Y^3 + 291 * Y^4 - 78 * Y^5 + 10 * Y^6) =
      PowerSeries.C (108 : ℤ) * Y^4 + PowerSeries.C (4992 : ℤ) * Y^5 +
      PowerSeries.C (21912 : ℤ) * Y^6 + PowerSeries.C (552 : ℤ) * Y^7 +
      PowerSeries.C (3492 : ℤ) * Y^8 + PowerSeries.C (-936 : ℤ) * Y^9 +
      PowerSeries.C (120 : ℤ) * Y^10 := by
    (norm_num; ring)
  have h := congrArg (PowerSeries.coeff n) generating
  rw [hl,hr] at h
  simp (disch := omega) only [mul_add, ← mul_assoc, map_add, coeff_aseries_term,
    coeff_C_term_zero, add_zero, Nat.sub_zero, mul_one] at h
  linarith

theorem corrected_solution : correctedTarget := ⟨generating, coefficients_recurrence⟩

end OMA.S_oeis_a147821_corrected

