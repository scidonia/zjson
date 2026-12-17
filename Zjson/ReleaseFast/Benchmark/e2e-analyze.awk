# e2e-analyze.awk -- the frozen V2 aggregation and gate rule.
#
#   awk -f Zigolean/ReleaseFast/Benchmark/e2e-analyze.awk -v mode=process \
#       -v manifest=.../expected/manifest.tsv \
#       -v refusals_file=.../expected/refusals.tsv \
#       -v equality_file=.../expected-v2/equality.tsv \
#       Zigolean/ReleaseFast/Benchmark/expected-v2/timings-process.tsv
#
#   awk -f Zigolean/ReleaseFast/Benchmark/e2e-analyze.awk -v mode=inproc \
#       -v manifest=.../expected/manifest.tsv \
#       -v refusals_file=.../expected/refusals.tsv \
#       Zigolean/ReleaseFast/Benchmark/expected-v2/timings-inproc-zig.tsv
#
# The rule, frozen before the first sample:
#
#   per document and arm   the round median is the middle of that round's 21
#                          samples; the per-round ratio is the release (or
#                          walk-zig) round median over the C-route (or
#                          walk-flat) round median.
#   per document ratio     the 3rd sorted (median) of the 5 per-round ratios;
#                          ppm = int(ratio * 1000000 + 0.5).
#   corpus aggregate       the median of the ten per-document ppm values (mean
#                          of the 5th and 6th under integer division when
#                          even), not a corpus-sum quotient.
#   within10               1 exactly when ppm <= 1100000.
#
# `mode=process` reads ROUND/ROUNDSTAT/ROW rows from two process arms and
# emits DOC/AGG/DISP/EQUALITY rows for the end-to-end gate.  `mode=inproc`
# reads the single Zig-linked driver's ARM/ROUND/ROUNDSTAT/ROW/PAIR rows and
# emits the walk-gate DOC/AGG/DISP rows plus the reported (not gated)
# native-entry/walk-committed supplement.
#
# The walk gate is the existing R7 rule: pass is the corpus median of the
# walk-zig/walk-flat ratios <= 1.10, with documents above 1.10 named as
# permitted exceptions.  The end-to-end gate is stricter: pass requires both
# the corpus median and every document <= 1.10.
#
# The program is a pure function of its files: no clock, no network, no write,
# no host-dependent branch, deterministic sort.
#
# Exit: 0 the block was written; 2 the inputs do not describe the frozen
# corpus, a required row is missing, or a row contradicts the rule.

BEGIN {
    FS = "\t"
    OFS = "\t"

    if (mode != "process" && mode != "inproc")
        err("missing or unknown -v mode")
    if (manifest == "" || refusals_file == "")
        err("missing -v manifest or -v refusals_file")
    nvalid = read_names(manifest, valid, valid_list)
    nref = read_names(refusals_file, refusal, refusal_list)
    if (nvalid == 0)
        err("no valid documents in " manifest)
    if (nref == 0)
        err("no refusal documents in " refusals_file)
    if (mode == "process" && equality_file == "")
        err("missing -v equality_file")
}

{
    if ($1 == "PROV") {
        key = $2
        value = $2
        sub(/=.*/, "", key)
        sub(/^[^=]*=/, "", value)
        prov[key] = value
        next
    }
    if ($1 == "ARM") {
        name = field($2, "name")
        present = field($3, "present")
        arm_present[name] = present + 0
        next
    }
    if ($1 == "PRE" || $1 == "ROUND" || $1 == "ROUNDSTAT" || $1 == "ROW" ||
        $1 == "PAIR") {
        doc = field($2, "doc")
        if (!(doc in valid) && !(doc in refusal))
            err("row for a document outside the frozen corpus: " doc)
        if (doc in refusal)
            err("refusal document " doc " has a timed row")
    }
    if ($1 == "ROUND" && mode == "process") {
        doc = field($2, "doc")
        arm = field($3, "arm")
        round = field($4, "round")
        if (arm != "release" && arm != "croute")
            err("ROUND names an unknown arm " arm)
        load1 = field($5, "load1")
        steal = field($6, "steal_ticks")
        run = field($8, "running")
        if (load1 == "" || load1 !~ /^[0-9]+(\.[0-9]+)?$/)
            err("ROUND " doc " " arm " round " round " lacks a recorded load1")
        if (steal == "" || steal + 0 != 0)
            err("ROUND " doc " " arm " round " round " steal_ticks " steal " is not zero")
        if (run == "" || run + 0 > 2)
            err("ROUND " doc " " arm " round " round " running " run " above 2")
        nround[doc, arm]++
        next
    }
    if ($1 == "ROUNDSTAT") {
        doc = field($2, "doc")
        arm = field($3, "arm")
        round = field($4, "round")
        n = ""
        med = ""
        mad = ""
        for (i = 2; i <= NF; i++) {
            if ($i ~ /^n=/)
                n = substr($i, 3)
            else if ($i ~ /^median_ns=/)
                med = substr($i, 11)
            else if ($i ~ /^mad_ns=/)
                mad = substr($i, 8)
        }
        if (n == "" || n + 0 != 21)
            err("ROUNDSTAT " doc " " arm " round " round " n is not 21")
        if (med == "" || med + 0 <= 0)
            err("ROUNDSTAT " doc " " arm " round " round " lacks a positive median_ns")
        key = doc SUBSEP arm SUBSEP round
        if (key in round_med)
            err("duplicate ROUNDSTAT for " doc " " arm " round " round)
        round_med[key] = med + 0
        nroundstat[doc, arm]++
        round_list[doc, arm, nroundstat[doc, arm]] = round
        next
    }
    if ($1 == "ROW") {
        doc = field($2, "doc")
        arm = field($3, "arm")
        n = ""
        med = ""
        mad = ""
        for (i = 2; i <= NF; i++) {
            if ($i ~ /^n=/)
                n = substr($i, 3)
            else if ($i ~ /^median_ns=/)
                med = substr($i, 11)
            else if ($i ~ /^mad_ns=/)
                mad = substr($i, 8)
        }
        if (n == "" || n + 0 != 105)
            err("ROW " doc " " arm " n is not 105")
        if (med == "" || med + 0 <= 0)
            err("ROW " doc " " arm " lacks a positive median_ns")
        if (mad == "")
            err("ROW " doc " " arm " lacks mad_ns")
        row_med[doc, arm] = med + 0
        row_mad[doc, arm] = mad + 0
        next
    }
    if ($1 == "PAIR" && mode == "inproc") {
        doc = field($2, "doc")
        a = field($3, "a")
        b = field($4, "b")
        ratio = field($5, "ratio")
        rounds = field($6, "rounds")
        if (a == "walk-zig" && b == "walk-flat") {
            if (doc in pair_ratio)
                err("duplicate walk-zig/walk-flat PAIR for " doc)
            pair_ratio[doc] = ratio + 0
            npair++
        }
        if (rounds == "" || rounds + 0 != 5)
            err("PAIR " doc " " a "/" b " rounds is not 5")
        next
    }
    if ($1 == "ROUND" && mode == "inproc") {
        doc = field($2, "doc")
        round = field($3, "round")
        load1 = field($4, "load1")
        steal = field($5, "steal_ticks")
        run = field($7, "running")
        if (load1 == "" || load1 !~ /^[0-9]+(\.[0-9]+)?$/)
            err("in-process ROUND " doc " round " round " lacks a recorded load1")
        if (steal == "" || steal + 0 != 0)
            err("in-process ROUND " doc " round " round " steal_ticks " steal " is not zero")
        if (run == "" || run + 0 > 2)
            err("in-process ROUND " doc " round " round " running " run " above 2")
        next
    }
    if ($1 == "PAIR" && mode == "process")
        err("process timings carry a PAIR row")
}

END {
    if (mode == "process")
        process_block()
    else
        inproc_block()
}

# ---------------------------------------------------------------------------
# process mode: release-executable / croute-executable, per document and median

function process_block(    d, a, k, arm, arms, ratios, m, ppmv, order, i, j, x,
                            maxp, minp, worst, exceptions, within_all,
                            median_ppm, within_median, relmad, v, eqrows,
                            eqident, line, f, doc, ident, klass, fdiff,
                            ndoc, nident, seen, q, rmed) {
    arms[1] = "release"
    arms[2] = "croute"
    if (arm_present["release"] + 0 != 0 || arm_present["croute"] + 0 != 0)
        err("a process ARM row is not expected")
    for (d in valid) {
        for (a = 1; a <= 2; a++) {
            arm = arms[a]
            if (nround[d, arm] + 0 != 5)
                err("document " d " arm " arm " does not carry 5 ROUND rows")
            if (nroundstat[d, arm] + 0 != 5)
                err("document " d " arm " arm " does not carry 5 ROUNDSTAT rows")
            if (!((d SUBSEP arm) in row_med))
                err("document " d " arm " arm " carries no ROW row")
        }
        for (k = 1; k <= 5; k++) {
            for (a = 1; a <= 2; a++) {
                q = d SUBSEP arms[a] SUBSEP round_list[d, arms[a], k]
                if (!(q in round_med))
                    err("missing ROUNDSTAT for " d " " arms[a] " round " k)
                rmed[a] = round_med[q]
            }
            if (rmed[2] <= 0)
                err("non-positive croute round median for " d)
            ratios[k] = rmed[1] / rmed[2]
        }
        ppmv[d] = int(median_array(ratios, 5) * 1000000 + 0.5)
        ndoc++
    }
    if (ndoc != nvalid)
        err("counted " ndoc " valid documents, want " nvalid)

    sort_docs(ppmv, order)
    maxp = ppmv[order[1]]
    minp = ppmv[order[1]]
    worst = order[1]
    exceptions = "none"
    within_all = 1
    for (i = 1; i <= nvalid; i++) {
        d = order[i]
        p = ppmv[d]
        if (p > maxp)
            maxp = p
        if (p < minp)
            minp = p
        if (p <= 1100000)
            within[d] = 1
        else {
            within[d] = 0
            within_all = 0
            exceptions = (exceptions == "none") ? d : exceptions "," d
        }
    }
    if (nvalid % 2 == 1)
        median_ppm = ppmv[order[(nvalid + 1) / 2]]
    else
        median_ppm = int((ppmv[order[nvalid / 2]] + ppmv[order[nvalid / 2 + 1]]) / 2)
    within_median = (median_ppm <= 1100000) ? 1 : 0
    e2e = (within_all == 1 && within_median == 1) ? "pass" : "fail"

    relmad = 0
    for (d in valid) {
        for (a = 1; a <= 2; a++) {
            v = int(row_mad[d, arms[a]] * 1000000 / row_med[d, arms[a]] + 0.5)
            if (v > relmad)
                relmad = v
        }
    }

    while ((getline line < equality_file) > 0) {
        if (line == "")
            continue
        if (line ~ /^document\tsection\texpected\t/)
            continue
        split(line, f, "\t")
        doc = f[1]
        if (!(doc in valid) && !(doc in refusal))
            err("equality row for a document outside the frozen corpus: " doc)
        if (doc in seen)
            err("duplicate equality row for " doc)
        seen[doc] = 1
        ident = f[7]
        klass = f[8]
        fdiff = f[9]
        eqrows++
        if (ident == "1" && klass == "agree" && fdiff == "none")
            eqident++
        else
            err("equality row " doc " is not identical/agree/none")
    }
    close(equality_file)
    if (eqrows != nvalid + nref)
        err("equality rows " eqrows " != " (nvalid + nref))
    if (eqident != eqrows)
        err("equality identical rows " eqident " != " eqrows)
    for (d in valid)
        if (!(d in seen))
            err("no equality row for " d)
    for (d in refusal)
        if (!(d in seen))
            err("no equality row for refusal " d)

    print "MODE", "process"
    for (i = 1; i <= nvalid; i++) {
        d = order[i]
        print "DOC", d, ppmv[d], fmt(ppmv[d]), within[d], i
    }
    print "AGG", "process", \
        "median_ppm=" median_ppm, \
        "median=" fmt(median_ppm), \
        "worst=" worst, \
        "worst_ppm=" maxp, \
        "min_ppm=" minp, \
        "range_ppm=" (maxp - minp), \
        "within10_all=" within_all, \
        "within10_median=" within_median, \
        "exceptions=" exceptions, \
        "e2e=" e2e
    print "DISP", "process", \
        "rel_mad_max_ppm=" relmad, \
        "rounds=" 5, \
        "reps=" 21
    print "EQUALITY", "process", "docs=" eqrows, "identical=" eqident
}

# ---------------------------------------------------------------------------
# inproc mode: walk gate from the driver's PAIR ratios, supplement from
# native-entry/walk-committed round medians

function inproc_block(    d, arms, narrms, a, arm, k, q, rmed, ratios,
                            ppmv, order, i, j, x, maxp, minp, worst,
                            exceptions, within_all, median_ppm,
                            within_median, relmad, v, medp, ndoc, nsupp,
                            supp_ppm, supp_order, native, committed) {
    if (prov["rounds"] + 0 != 5)
        err("PROV rounds is not 5")
    if (prov["reps"] + 0 != 21)
        err("PROV reps is not 21")
    arms[1] = "walk-committed"
    arms[2] = "walk-flat"
    arms[3] = "native-entry"
    arms[4] = "walk-zig"
    narrms = 4
    for (a = 1; a <= narrms; a++)
        if (arm_present[arms[a]] + 0 != 1)
            err("the driver does not carry " arms[a])

    for (d in valid) {
        if (!(d in pair_ratio))
            err("no walk-zig/walk-flat PAIR for " d)
        for (a = 1; a <= narrms; a++) {
            arm = arms[a]
            if (nroundstat[d, arm] + 0 != 5)
                err("document " d " arm " arm " does not carry 5 ROUNDSTAT rows")
            if (!((d SUBSEP arm) in row_med))
                err("document " d " arm " arm " carries no ROW row")
            if (!((d SUBSEP arm) in row_mad))
                err("document " d " arm " arm " carries no mad_ns")
            for (k = 1; k <= 5; k++) {
                q = d SUBSEP arm SUBSEP round_list[d, arm, k]
                if (!(q in round_med))
                    err("missing ROUNDSTAT for " d " " arm " round " k)
            }
        }
        ppmv[d] = int(pair_ratio[d] * 1000000 + 0.5)
        ndoc++
    }
    if (ndoc != nvalid)
        err("counted " ndoc " valid documents, want " nvalid)

    sort_docs(ppmv, order)
    maxp = ppmv[order[1]]
    minp = ppmv[order[1]]
    worst = order[1]
    exceptions = "none"
    within_all = 1
    for (i = 1; i <= nvalid; i++) {
        d = order[i]
        p = ppmv[d]
        if (p > maxp)
            maxp = p
        if (p < minp)
            minp = p
        if (p <= 1100000)
            within[d] = 1
        else {
            within[d] = 0
            within_all = 0
            exceptions = (exceptions == "none") ? d : exceptions "," d
        }
    }
    if (nvalid % 2 == 1)
        median_ppm = ppmv[order[(nvalid + 1) / 2]]
    else
        median_ppm = int((ppmv[order[nvalid / 2]] + ppmv[order[nvalid / 2 + 1]]) / 2)
    within_median = (median_ppm <= 1100000) ? 1 : 0
    walk = (within_median == 1) ? "pass" : "fail"

    relmad = 0
    for (d in valid) {
        for (a = 1; a <= narrms; a++) {
            arm = arms[a]
            v = int(row_mad[d, arm] * 1000000 / row_med[d, arm] + 0.5)
            if (v > relmad)
                relmad = v
        }
    }

    print "MODE", "inproc"
    for (i = 1; i <= nvalid; i++) {
        d = order[i]
        print "DOC", d, ppmv[d], fmt(ppmv[d]), within[d], i
    }
    print "AGG", "inproc", \
        "median_ppm=" median_ppm, \
        "median=" fmt(median_ppm), \
        "worst=" worst, \
        "worst_ppm=" maxp, \
        "min_ppm=" minp, \
        "range_ppm=" (maxp - minp), \
        "within10_all=" within_all, \
        "within10_median=" within_median, \
        "exceptions=" exceptions, \
        "walk=" walk
    print "DISP", "inproc", \
        "rel_mad_max_ppm=" relmad, \
        "rounds=" 5, \
        "reps=" 21

    # The reported supplement: native-entry over walk-committed, same formula.
    for (d in valid) {
        for (k = 1; k <= 5; k++) {
            q = d SUBSEP "native-entry" SUBSEP round_list[d, "native-entry", k]
            native = round_med[q]
            q = d SUBSEP "walk-committed" SUBSEP round_list[d, "walk-committed", k]
            committed = round_med[q]
            if (committed <= 0)
                err("non-positive walk-committed round median for " d)
            ratios[k] = native / committed
        }
        supp_ppm[d] = int(median_array(ratios, 5) * 1000000 + 0.5)
        nsupp++
    }
    if (nsupp != nvalid)
        err("supplement counted " nsupp " documents, want " nvalid)
    sort_docs(supp_ppm, supp_order)
    if (nvalid % 2 == 1)
        medp = supp_ppm[supp_order[(nvalid + 1) / 2]]
    else
        medp = int((supp_ppm[supp_order[nvalid / 2]] + supp_ppm[supp_order[nvalid / 2 + 1]]) / 2)
    for (i = 1; i <= nvalid; i++) {
        d = supp_order[i]
        print "NATIVE", d, supp_ppm[d], fmt(supp_ppm[d]), i
    }
    print "NATIVEAGG", "inproc", \
        "median_ppm=" medp, \
        "median=" fmt(medp), \
        "worst=" supp_order[1], \
        "worst_ppm=" supp_ppm[supp_order[1]], \
        "min_ppm=" supp_ppm[supp_order[nvalid]]
}

# ---------------------------------------------------------------------------

function sort_docs(ppmv, order,    i, j, x) {
    for (i = 1; i <= nvalid; i++)
        order[i] = valid_list[i]
    for (i = 2; i <= nvalid; i++) {
        x = order[i]
        j = i - 1
        while (j >= 1 && after(ppmv[x], x, ppmv[order[j]], order[j])) {
            order[j + 1] = order[j]
            j--
        }
        order[j + 1] = x
    }
}

function after(px, x, py, y) {
    return (px > py) || (px == py && x < y)
}

function median_array(a, n,    i, j, b, x) {
    for (i = 1; i <= n; i++)
        b[i] = a[i]
    for (i = 2; i <= n; i++) {
        x = b[i]
        j = i - 1
        while (j >= 1 && b[j] > x) {
            b[j + 1] = b[j]
            j--
        }
        b[j + 1] = x
    }
    return (n % 2 == 1) ? b[(n + 1) / 2] : (b[n / 2] + b[n / 2 + 1]) / 2
}

function field(token, key,    v) {
    v = token
    if (index(v, key "=") != 1)
        err("expected " key "= in row field " token)
    sub("^" key "=", "", v)
    return v
}

function err(message) {
    print "e2e-analyze: " message > "/dev/stderr"
    exit 2
}

function fmt(p) {
    return sprintf("%d.%06d", int(p / 1000000), p % 1000000)
}

function read_names(path, into, list,    line, fields, n, name) {
    n = 0
    while ((getline line < path) > 0) {
        if (line == "")
            continue
        split(line, fields, "\t")
        if (fields[1] == "name" || fields[1] == "")
            continue
        name = fields[1]
        into[name] = 1
        list[++n] = name
    }
    close(path)
    if (n == 0)
        err("cannot read document names from " path)
    return n
}
