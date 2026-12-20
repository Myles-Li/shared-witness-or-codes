#set document(title: "Pairing information in shared-witness queries", date: none)
#set page(paper: "a4", margin: (x: 23mm, y: 24mm))
#set text(font: "Libertinus Serif",size: 11.1pt,lang: "en")
#set par(leading: .61em,justify: true)
#let ink=rgb("132e46")
#let teal=rgb("006c67")
#let slate=rgb("415a6b")
#let frost=rgb("eef5f5")
#let topic(x)=block(above: 12pt,below: 6pt,text(fill:teal,weight:"bold",size:12.4pt,x))
#let title(x)=block(above: 0pt,below: 14pt,text(fill:ink,weight:"bold",size:21pt,x))
#let note(body)=block(fill:frost,inset:10pt,stroke:(left:2pt+teal),width:100%,body)
#let legend(x)=block(above:6pt,below:9pt,text(fill:slate,size:9.5pt,x))
#let gridtab(cols,..cells)={
  set text(size:10pt)
  table(columns:cols,align:(x,y)=> if x==0 {left} else {right},inset:5pt,
    stroke:(x,y)=>(bottom:.45pt+rgb("cfdddd")),
    fill:(x,y)=> if y==0 {rgb("dbecea")} else if calc.odd(y) {none} else {rgb("f4f7f8")},..cells)
}
#show link: set text(fill:teal)
#let cite(url,name)=link(url,text(name))
#let ar(id,name)=cite("https://arxiv.org/abs/"+id,name)
#text(fill:teal,weight:"bold",size:10pt,tracking:1.1pt)[RESEARCH NOTE   /   DECEMBER 2026]
#v(9pt)
#text(size:27pt,weight:"bold",fill:ink)[Pairing information in \ shared-witness queries]
#v(5pt)
#text(fill:slate,size:14pt)[Binary OR summaries with exact marginal counts]
#v(10pt)
If a film lists Jo Reed and Kim Bell, a summary of first names and surnames alone also fits Jo Bell and Kim Reed. Against a second film listing Jo Reed alone, one cast gives a witness and the other gives none. Even perfect recognition of each name fragment leaves an ambiguity. Which summaries can eliminate it, and at what cost?

#topic[Abstract]
We study two separately encoded lists of at most $s$ distinct pairs. Both attribute histograms are free and exact. An adversary can flip $e$ additional bits per list. When all singleton probes are legal, zero-error answering requires recovery of each list within its histogram class. Unrestricted encoders therefore need a binary code for at most $s!$ messages, and exactly that many messages are needed when both attributes have at least $s$ possible values.

A common bank of OR tests faces a stronger constraint. We convert any successful bank into error-tolerant disjunct columns by filling disjoint rectangles of cells. If both alphabet sizes are at least $s$ and their product is polynomial in $s$, the sharp order for general lists is $Theta(s^2+s e)$ bits, compared with $Theta(s log s+e)$ for arbitrary encoding. A different argument for matchings extracts a disjunct subfamily by removing conflicting covers. We also separate a bank chosen from the histograms from an unrestricted encoder.

#note[*A practical check.* A neural head that predicts whole-name buckets beat one that predicts name fragments on a movie-ID task. A direct head writing fourteen identifiers under the same parameter budget did better still. It solved 4,236 of 4,305 positive queries at zero observed false positives on 4,326 hard negatives. Transfer to paper titles was sensitive to wording and calibration.]
#topic[What changes relative to earlier work]
Classical disjunct matrices give an upper bound without histograms. Separating all candidate lists would impose extra constraints here. Our lower bounds use only conflicts within histogram classes, with the same tests shared across classes. Coding bounds, group-test classification and neural set operations are established tools. The experiments probe the reason for a performance difference. Their floating-point predictions do not satisfy the hypotheses of the bit bounds.

#pagebreak()
#title[1   Which records must be distinguishable?]
Let $R,C$ be finite alphabets and $U=R times C$. An allowed roster $S subset.eq U$ has size at most $s$. The side information $m(S)$ counts occurrences of each row and each column. The encoder has $b$ further binary coordinates. Only the two side messages and the two received words reach the decoder. A valid query has intersection size zero or one, and requires the exact intersection. Both lists are complete relative to the specified records. Incomplete records require a separate unknown state.

#topic[Proposition 1. The exact finite problem]
Assume all one-element probes are allowed on the opposite side. Put $D=2e+1$. Within every fibre (the set of rosters sharing a value of $m$), the words assigned to any two distinct rosters must be at Hamming distance at least $D$. This condition also suffices on both sides.

*Proof.* Choose an edge of the symmetric difference and use the same clean singleton probe in the two worlds. If the distance were at most $2e$, split the differing coordinates between the two words to obtain a shared received word. The correct outputs differ. Conversely, the radius-$e$ balls in each fibre are disjoint. Recover each roster separately and intersect. This direction even recovers multiple witnesses. $square$
 
Without singleton probes the same conflict argument needs an allowed probe with two valid queries and different answers. On the two perfect matchings of a single two-by-two square, allowing only those two full lists on both sides leaves only empty valid intersections. Zero bits suffice. More generally, for a fixed menu of probes the conflict graph need not be complete.

#topic[Corollary 2. Unrestricted coding]
For maximum fibre size $M$, the minimum length is the least $b$ for which $A_2(b,D) >= M$, where $A_2$ denotes the maximum binary code size of that length and minimum distance. A codebook can be reused across fibres. For $s <= min(abs(R),abs(C))$ and all rosters allowed, $M=s!$. Indeed, label the row and column occurrences of a size-$t$ fibre, with multiplicity. Each roster is represented by a bijection between the two sets of occurrences. A bijection specifies at most one simple roster, so at most $t!$ are possible. Distinct rows and columns attain $s!$.

With no flips the exact length is $ceil(log_2 M)$. For $M>=2$, $b>=max(D,ceil(log_2 M))$. If $M<=2^H$, then $b=4(H+2e+1)$ suffices. A radius-$2e$ ball of volume $V$ satisfies $V 2^(b-2e) <= 3^b$ by weighting subsets of size $j$ by $2^(b-j)$ and summing. Thus $M V < 2^b$, and greedy packing works. This is the classical Gilbert argument. When $M=1$, zero bits suffice for every error allowance. These are information costs. Efficient enumeration of a restricted fibre is a separate problem.

#note[*A worked scale.* For eight distinct first and second attributes, all 40,320 pairings share the same histograms. In the absence of bit flips, fifteen bits leave at least two pairings indistinguishable. Sixteen bits suffice by indexing permutations. The cost of conveying the two sets of labels is excluded throughout.]

#pagebreak()
#title[2   A lower bound with free histograms]
A fixed OR bank assigns every edge $x$ a set $F_x$ of active coordinates. The message is $union.big_(x in S) F_x$. Call a family $(L_i)$ *$(k,z)$-disjunct* if, against any at most $k$ other columns, every target has at least $z$ coordinates outside their union. This definition includes the empty background.

#topic[Theorem 3. Disjoint rectangles of cells]
Assume arbitrary simple rosters of size at most $s$. Take $m$ edge-disjoint two-by-two rectangles. They may share rows or columns. For $4k+2<=s$, the unions of the four edge columns of each rectangle form a $(k,D)$-disjunct family in the original $b$ coordinates. In particular one can take
$ m=floor(abs(R)/2) floor(abs(C)/2). $

*Proof.* Fill all four cells in each of at most $k$ other rectangles. Compare adding the diagonal and adding the opposite diagonal of the target. The backgrounds and both histograms coincide across the comparison. The two distinct rosters each use at most $4k+2$ edges. Every coordinate where the OR words differ is lit somewhere in the target rectangle and dark on the whole background. Proposition 1 requires at least $D$ such coordinates. Grouping each alphabet in disjoint pairs gives the displayed grid. $square$

#note[*The direction of inference matters.* Disjunctness of the rectangle unions is necessary. For an upper bound it suffices that the original edge columns be $(s,D)$-disjunct. A differing edge then supplies $D$ bits against the other roster.]

#topic[Corollary 4. Finite costs]
If $m>=k+1$, then
$ b >= max((k+1) D, min(m,(k+1)(k+2)/2)). $
For the first term choose $k+1$ columns. Their private parts relative to this group are disjoint. For the second, consider a $(k,1)$-disjunct matrix with fewer rows than columns. Some column has no globally private row. Its weight exceeds $k$, since otherwise one other column per lit row would cover it. Delete that column and its lit rows. For $k>=1$ the surviving family is $(k-1,1)$-disjunct, by using the deleted column as one extra blocker. The row deficit persists. At $k=0$ at least one row is needed. Summing gives the triangular bound. This is a private-row peeling argument.

#topic[Exact small instances]
For a finite universe give every test subset a nonnegative integer multiplicity. Minimize the sum, requiring at least $D$ separating tests per within-fibre pair. Proposition 1 gives equality with the optimum. Exhaustive enumeration gives three bits on a three-by-three grid at $s=3,e=0$ (row-major bit masks 1, 20, 264), and one at $s=2,e=0$ (mask 84). These small cases do not determine the growth rate.

#pagebreak()
#title[3   A construction and a restricted family]
#topic[Theorem 5. Sharp order on polynomial grids]
Let $s>=2$, $s<=min(abs(R),abs(C))$ and $abs(U)<=s^(L+1)$ for a fixed positive integer $L$. For arbitrary simple rosters, the least length of a common OR bank is $Theta_L (s^2+s e)$, uniformly in $e$. The unrestricted length is $Theta(s log s+e)$.

*Proof.* In Corollary 4 take $k=floor((s-2)/4)$. Both the grid size and the triangular term are at least constant multiples of $s^2$. For the other direction use the Kautz-Singleton construction. Take a prime $s(L+1)<q<=2s(L+1)$ by Bertrand's postulate. Label the cells by distinct polynomials of degree at most $L$ over the field of $q$ elements. A column marks the $q$ points on its graph among $q^2$ points. Two columns meet at most $L$ times by the root bound. Against $s$ others at least $q-s L>=s$ marks survive. Repeat each coordinate $ceil(D/s)$ times and apply the sufficient condition on page 3. Corollary 2 and the last half of the factors of $s!$ give the unrestricted order. $square$

#topic[Theorem 6. Matchings with variable support]
Now each attribute value appears at most once per roster. Use $m$ squares with pairwise disjoint row and column supports. Write $A_i,B_i$ for the two orientation words of square $i$. For $4k+2<=s$ a common successful bank has a $(k,e+1)$-disjunct subfamily of $A$ or $B$ of size at least $m/(2k+2)$.

*Proof.* Call $i$ good if every choice of at most $k$ other $A$ columns leaves more than $e$ target marks. If enough are good, take them. For each bad $i$, fix one covering set $N_i$ leaving at most $e$ marks. Join bad vertices to their bad blockers. Within any remaining vertex set there are at most $k$ outgoing edges per vertex on average and therefore some vertex has at most $k$ incoming edges. Keep that vertex, remove it and its neighbours, and repeat. Each choice removes at most $2k+1$ vertices. If fewer than $m/(2k+2)$ were good, the retained bad set has at least the required size.

Suppose a retained $B_i$ has at most $e$ uncovered marks against $k$ or fewer other retained $B$ columns. Their indices avoid $N_i$. Place these two sets of blockers together in their respective orientations and switch square $i$. This uses at most $4k+2$ edges, with both rosters matchings. At most $e$ marks can differ in each direction, contradicting Proposition 1. $square$

#legend[This also verifies the weaker initial denominator $4k+2$. The proof cannot fill both orientations of a matching block. A large grid of cells alone gives no matching-only quadratic bound.]

#topic[Why the two proofs differ]
Use bit masks 0 and 3 on one square and 1 and 6 on another. The four simultaneous orientation choices give OR masks 1, 6, 3 and 7. Each is distinct. Yet taking both orientations of the second square gives mask 7 and hides the first square completely. This background is legal only when repeated attribute values are allowed. The example also separates the two single-square cases on each support. It diagnoses the failure of the full-background argument on this restricted family.


#pagebreak()
#title[4   What can change with the margins?]
The previous constructions use one test bank for every possible roster. A different interface chooses the bank after seeing the exact margins. Its tests must still be shared by every roster with those margins. Choosing an arbitrary bank privately after reading the roster, with no charge for transmitting the bank, can encode an arbitrary message on a nonempty roster just by selecting all or no edges for each bit. That interpretation imposes no useful OR restriction.

#topic[Proposition 7. A cost that remains on matchings]
For matchings of size at most $s>=2$ on alphabets of size at least $s$, a bank chosen by the margins needs $Theta(s log s+s e)$ bits, assuming singleton probes. The same order holds for a common bank on an $s$-by-$s$ grid of matchings.

*Proof.* The factorial bound applies to a fixed set of $s$ rows and columns. In that fibre, independently orient $l=floor(s/2)$ disjoint squares and hold one additional edge fixed if needed. Adjacent vertices of this Boolean cube differ in one orientation. Each adjacent pair needs distance $D$.

For one output bit on the cube, each block contributes a constant or a single Boolean literal to its OR. A constant output separates no edge. Otherwise the bit is a disjunction of $u>=1$ literals on distinct blocks. It is dark at $2^(l-u)$ vertices and changes along $u$ edges from each such vertex. Thus it separates $u 2^(l-u)<=2^(l-1)$ edges. Counting $D$ separations on each of $l 2^(l-1)$ undirected edges gives $b>=l D$. This bound is exact on the switch cube itself. Reserve $D$ distinct coordinates for each block and light them only in its second orientation. A full matching fibre can contain additional permutations.

For an upper bound label the active columns by their ranks. Reserve one segment for each active row and write a binary code of minimum distance $D$ for its column rank there. Each segment is written by a single edge, so OR implements this code. Corollary 2 gives $O(log s+e)$ bits per segment. On the square grid use absolute row segments and column labels, since the margins already identify unused rows. $square$

On growing alphabets the distinction matters. When both sides have at least $s^3$ labels and their product is polynomial in $s$, Theorem 6 with disjoint squares supplies order $s^2$ columns after thinning. Corollary 4's counting argument and Theorem 5's upper construction then give order $s^2+s e$ even for matchings. Intermediate alphabet sizes are not classified here.

#topic[Average error changes the question]
For a population supported on one known pairing per margin value, the margins suffice, even on a large grid. If two equally likely worlds present identical observations and need different outputs, even randomization has success at most one half on that pair. More generally a decoder can choose the most probable answer for each observed transcript. For a fixed observation law its minimum error is one minus the sum, over transcripts, of the largest joint mass of that transcript and any one answer. This elementary decision rule depends on the query distribution. It gives no distribution-free reason for a fitted model to approach the worst-case bounds.

#pagebreak()
#title[5   Measuring a learned summary]
The formal model separates interfaces. To test a practical interpretation, we train small networks on single records. The networks do not receive exact histograms. Their outputs are real scores and they see the full name catalogue during training. The tests below ask which summary and decoding choices help on two closed collections.

#topic[Data and splits]
For films we use #cite("https://github.com/servant-42/wikipedia-movie-data","Wikipedia Movie Data") (2010-2019), taking the first nonempty cast per title and year. Normalize whitespace, remove duplicate strings, and require at least two multiword names. The resulting 2,378 films have 19,606 associations with 8,325 distinct strings. The two attributes are the first word and the remainder. An identity is a string, with no guarantee of real-world disambiguation or complete credits.

Sample 12,000 unordered pairs with a unique common string and 12,000 disjoint pairs sharing a first word. Assign records independently to a calibration pool with probability 0.4, otherwise to test. Drop cross-pool pairs. All individual facts, including test records, are training data. The 1,955 positive and 1,952 negative calibration pairs never update weights. For each scoring rule, accept above the upper empirical 95th percentile of negative calibration scores (higher order statistic, strict inequality). Negative infinity means no candidate. Compare two training recipes and temperatures 1 and 2 on calibration positives. Recipe one and temperature 1 were always selected. The initial pilot used only negative pairs for thresholding. Films are development data.

For text transfer we use #cite("https://github.com/acl-org/acl-anthology","ACL Anthology") 2024 and 2023 ACL volumes. Ignore papers with missing author components and require at least two distinct normalized author strings. Apply the same pair procedure, capped at the available count. Use the selected film settings, retrain on single papers and reset thresholds on calibration papers. Three seeds (3, 7, 11) share questions. Repeated answers are dependent through their records. We report descriptive averages, without treating them as independent samples.

#topic[Readouts]
The main architecture maps a film ID or a hashed title prompt to 96 features, then to 512 logits. Train 36 epochs by AdamW with batches of 256. The first recipe uses learning rate 0.055 and binary positive weight 4. The second uses 0.035 and weight 1 (64 for dense identity). Slot heads use categorical cross-entropy. *Parts* uses four 64-bucket hashes per attribute. *Whole* uses eight for the full string. *Balanced* assigns whole strings greedily by decreasing frequency to a lightest bucket, breaking ties randomly. The target is bucket presence in one record.

The score for a name sums log-sigmoids across buckets and records. A full scan considers the entire vocabulary. Bounded decoding uses the two highest joint buckets of the first group, concatenates their postings in score order, caps at 512 identities and rescores only those identities. No fallback scan is used. This is a particular approximate index and can discard the answer.

#pagebreak()
#title[6   What the movie result measures]
Direct slots sort a record's identities by descending single-record frequency, then lexical ID. Predict up to eight IDs as four hexadecimal digits each, padded with a reserved ID. Decode by digit argmax, intersect the two predictions and sum digit log-probabilities to rank common IDs. Ignore padding and invalid IDs. No gold rosters, candidate scans or learned pair parameters are needed at inference. This network still memorizes single records.

#gridtab((2.3fr,1fr,1fr,1fr,1fr),
  [Readout],[Correct %],[False + %],[Work],[Batch s],
  [Parts / scan],[59.87],[5.22],[8,325],[0.969],
  [Whole / scan],[73.21],[4.83],[8,325],[0.999],
  [Parts / bounded],[63.15],[5.22],[326.0],[0.440],
  [Whole / bounded],[70.80],[4.38],[263.6],[0.385],
  [Balanced / bounded],[74.25],[5.75],[260.2],[0.384],
  [Dense / logistic],[22.71],[4.92],[8,325],[0.410],
  [Dense / softmax\*],[81.13],[4.51],[8,325],[0.32],
  [Eight slots],[91.48],[0.00],[64 pairs],[0.134],
  [Fourteen slots\*],[98.40],[0.00],[196 pairs],[0.17],
  [Thirty-six slots\*],[60.53],[1.21],[1,296 pairs],[0.33],
  [Full list table],[100.00],[0.00],[set join],[0.018])
#legend[Table 1. Exact name on positives (4,305) and any name on disjoint pairs (4,326). Work is mean candidates or pairwise slot comparisons. Batch seconds include one forward pass over all records and test joins, with logits reused. Median of three runs except the table. Asterisks mark exploratory controls, with preparation and joining timed separately then added. Times are implementation observations.]

#topic[Strong controls change the ranking]
The dense head has 25 features to match parameters. Changing its training to cross-entropy on a uniform distribution over true names and scoring with summed log-softmax rescues much of its performance. Fourteen slots use five base-seven digits each (490 logits). All 2,378 truncated lists decoded exactly for all three seeds. The 69 misses all involve ranks above fourteen on one side. In the first miss, record indices 1705 and 1961 place name 8027 at ranks 6 and 18. With thirty-six 14-bit binary slots, the same oracle would retain 4,304 answers, yet only 1,468-1,535 rosters decoded exactly. A larger capacity on paper did not make the targets easier to learn.

#topic[Selection and threshold checks]
Eight alphabetical slots get 2,950 hits versus 3,938 by frequency. Two frequent names get 1,580. All decode the supplied targets exactly. With gold lists, two names *per first word* get 4,292. In the earlier uncalibrated 12,000-positive pilot, requiring all eight learned buckets gave 28,699 unique hits for parts and 25,388 for whole across three seeds. Requiring seven reversed the order (28,561 versus 29,473). The respective false-positive counts were 3,706 versus 2,389 and 11,052 versus 6,388 out of 36,000 trials.

#pagebreak()
#title[7   Wording and identity interventions]
#topic[Changing the prompt]
For each of 1,019 ACL 2024 papers, hash all lowercased UTF-8 four-byte windows of a prompt into 1,019 counts and normalize. Alternate two training templates, “Authors of …” and “Who wrote …?” Test the first template and “Which researchers contributed to the paper titled ‘…’?” with the same literal title. The input consists of two independently phrased fields. The join is programmed. The system does not parse a joint question.

#gridtab((2fr,1fr,1fr,1fr,1fr),
  [Readout],[Familiar],[False +],[New],[False +],
  [Whole / scan],[68.92],[5.20],[6.77],[2.07],
  [Whole / bounded],[53.19],[4.93],[5.35],[1.97],
  [Parts / bounded],[4.96],[3.50],[0.19],[2.32],
  [Balanced / bounded],[59.45],[5.30],[7.61],[4.79],
  [Eight slots],[59.64],[2.20],[0.64],[4.88],
  [Dense / logistic],[40.17],[4.78],[10.70],[7.59])
#legend[Table 2. Positive accuracy and false-positive percentages. The 517 positive and 3,443 negative pairs are identical across templates. Thresholds use familiar prompts.]

#topic[An explicit title vocabulary]
A post hoc control retains only eight-byte windows present in the corpus of titles before hashing. This adds a title-fragment dictionary. Retrain parts, whole and direct slots on the resulting features. Freeze this choice for ACL 2023 (1,230 papers), including the two-name control. No weights transfer between years. Different paper sets can share authors. Columns below use the new wording.

#gridtab((2fr,1fr,1fr,1fr,1fr),
  [Readout],[2024],[False +],[2023],[False +],
  [Parts / bounded],[1.81],[3.23],[10.38],[4.32],
  [Whole / bounded],[49.00],[2.55],[56.66],[11.70],
  [Whole / recalibrated],[52.61],[4.96],[54.87],[5.94],
  [Eight slots],[48.23],[0.84],[23.51],[3.01],
  [Two slots],[70.15],[0.01],[36.36],[0.22])
#legend[Table 3. Same metrics, with 726 positives and 3,836 negatives in 2023. The recalibrated row uses the new prompt on disjoint calibration papers. The other rows use familiar calibration prompts. Two slots use the eight-slot head with six forced padding positions.]

#topic[Swapping pairs without hashing]
In an eight-by-eight universe we use 16 disjoint rectangles of cells, both orientations as separate records, and all 64 singleton probes. Every entity occurs twice. Swap the orientations assigned to each pair of record IDs and retrain with identical randomness. Across the two worlds a probe changes from a match to an empty result or conversely. Repeated one-hot marginal targets give identical network outputs and zero of 128 paired successes per seed. Repeated whole-entity indicators and direct slots each get 128. This controls frequency and removes hashing. It cannot identify the cause of the entire movie gap.


#pagebreak()
#title[8   Costs and limits of the evidence]
#topic[What the system retains]
For films the shared heads have 277,952 parameters, or 1,111,808 bytes in float32. The dense baseline uses 275,900 parameters. All need an ID-to-name dictionary (143,760 bytes as UTF-8 plus 32-bit offsets). For a title-to-ID interface add 57,488 bytes of film keys and offsets plus a lookup implementation. Our film models receive IDs directly. Whole and parts also store eight bytes per identity for bucket assignments and, in bounded mode, 33,560 bytes for 32-bit postings and offsets. Direct slots use neither. Frequency is computed from the same training records and can be discarded after fitting.

An exact flat list table with 16-bit IDs and 32-bit offsets takes 48,728 bytes beyond the common dictionary. Eight independently learned binary IDs per row take 1,065,344 bytes in float32. One gradient step suffices for that direct parameter table. It reproduces the 3,938 hits of the eight-slot head. This is a storage comparator. Exact lookup on complete records is cheaper than any tested neural readout in these conditions.

#topic[Time is a separate budget]
On an i9-13900HX, below-normal priority, one numerical CPU thread, six movie fits across seeds and recipes took 9.50 s for parts, 11.38 s for whole, 15.45 s for slots and 76.70 s for dense logistic. Calibration sweeps took 12.30, 12.16, 0.96 and 3.25 s respectively, including both retrieval modes where applicable. The median additional fourteen-slot fit took 3.67 s including target construction. Timings vary with load and initialization. Target and index preparation are timed separately for the main comparison. Matching parameters did not equalize training time.

The text vocabulary control adds 321,216 and 351,000 bytes of raw eight-byte keys for 2024 and 2023. Python sets, object headers, workspace, model runtime and allocator overhead are extra. In the 2024 control, median single-query time including prompt hashing and both forwards was about 390 microseconds for bounded whole and 447 for two slots (median of three seed medians, 100 calls per seed after ten warm-ups). The batch comparison favours slots, while these unit timings favour the bucket index. A batch scan materializes a record-by-name matrix. One such movie float32 array alone costs about 75.5 MiB.

#topic[Interpretation]
A whole identity resolves a real ambiguity. The data also reveal a competitive explanation for many successes. Memorize a few frequent identities, then join. The direct predictions on films even reproduce the target lists exactly after truncation. The title experiments show that neither the best list length nor an acceptable false-positive rate survives all changes in input. The mathematical guarantees assume error-bounded binary observations, unlike learned logits. An exact-list control starts at resolved keys and excludes title identification. None of these results establishes a gain in a general language model, a reliable abstention rule with missing facts, or a benefit over exact access to a complete catalogue.

#pagebreak()
#title[9   Prior results and verification]
#topic[Group testing and coding]
#cite("https://link.springer.com/article/10.1007/s10878-026-01429-0","Idalino and Moura (2026)"), Section 1 and Definitions 2.1-2.2, distinguish cluster-constrained cover-free families from separation of a family of possible defective sets. In #ar("2202.04988","Gonen, Langberg and Sprintson"), Definition 2 and Theorem 3, every possible edge must be identified. Claim 5 uses all fixed-size subsets of a subuniverse. #ar("2211.04264","Vorobyev, Theorem 2") gives a nonadaptive upper bound. See also #ar("2307.09608","De Bonis, Corollary 1") and #ar("2404.18783","De Bonis, Corollary 2").

One could make each possible roster a hyperedge on cells. Requiring separation across all edges is stronger than requiring it only within each margin class. Applying a theorem within one class misses the shared-bank constraint. In particular, in a square perfect-matching class, the latter Corollary 2 uses a density condition of the form $abs(E)>=n^(lambda c')$ with $c'>2/3$. Here $n=s^2$, $lambda=s-2$ and $abs(E)=s!$, too small asymptotically. Theorem 3 instead uses many classes simultaneously.

The polynomial construction is Kautz and Singleton's superimposed-code method, reviewed in #cite("https://proceedings.mlr.press/v70/ubaru17a.html","Ubaru and Mazumdar (2017), Section 4.2"). Their Theorem 1 concerns probabilistic partial recovery. See #cite("https://www.cs.cmu.edu/~venkatg/teaching/codingtheory/notes/notes2.pdf","Guruswami, Notes 2, Lemma 3") for greedy packing. #cite("https://doi.org/10.1137/S0097539702420139","Learning a Hidden Matching") uses vertex-induced tests. #ar("1304.1217","Sağlam and Tardos") study interactive randomized communication. Neither query model is the arbitrary fixed OR bank here.

#topic[Learning and retrieval]
#ar("2407.20564","CLR-Fact, Table 5") isolates set operations. #cite("https://aclanthology.org/2023.acl-long.784/","QUEST") studies retrieval with implicit set queries. #cite("https://proceedings.neurips.cc/paper_files/paper/2020/file/fe74074593f21197b7b7be3c08678616-Paper.pdf","EmQL, Theorem 1") uses sketches and candidate supersets. #ar("1910.13830","MACH") uses hashed classifiers. #ar("2006.14084","Ubaru et al.") study data-dependent grouping. #ar("2011.03459","CQD"), #ar("2301.12313","its adaptation") and #cite("https://aclanthology.org/2024.findings-acl.819/","CKGC") motivate composing and calibrating single-fact scores. We do not claim the first use of these operations or an exhaustive benchmark against those systems.

#topic[Verification and disclosure]
The accompanying Lean file proves the finite reductions, counting and construction bounds. Its exact scope, assumptions and commands are in the repository. The empirical results can be regenerated from pinned public sources. The research question and pilot originated in AI4Math. Codex assisted with derivations, code, formalization, experiments and writing. This note has not undergone external peer review.

