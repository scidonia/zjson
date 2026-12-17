# rate.awk -- derived walk and write rates from one filtered timings file.
#
#   awk -f Zigolean/ReleaseFast/Benchmark/rate.awk -v mode=fast \
#       Zigolean/ReleaseFast/Benchmark/expected/timings-fast.tsv
#
# Input: the harness's filtered `timings.tsv` rows.  Only `ROW` rows for the
# `walk-flat` and `walk-zig` arms are read; every other row is ignored.  The
# derivation is fixed:
#
#   doc_s   = 1 / (median_ns / 1e9)
#   mib_s   = (bytes / 1048576) / (median_ns / 1e9)
#   mword_s = (count / 1e6) / (median_ns / 1e9)      # tape words written
#
# The per-arm aggregate is a corpus-sum quotient over the per-document
# medians, not one measured run of all documents:
#
#   doc_s   = docs / (sum_median_ns / 1e9)
#   mib_s   = (sum_bytes / 1048576) / (sum_median_ns / 1e9)
#   mword_s = (sum_count / 1e6) / (sum_median_ns / 1e9)
#
# The program is a pure function of its input file: no clock, no network, no
# write, no host-dependent branch.  Documents are emitted in first-seen order,
# arms flat then zig.
#
# Exit: 0 the rates were written; 2 a required row is missing or invalid.

BEGIN {
    FS = "\t"
    OFS = "\t"
    if (mode == "")
        err("missing -v mode")
    narms = 2
    armname[1] = "walk-flat"
    armname[2] = "walk-zig"
}

$1 == "SECTION" {
    name = $2
    sub(/^name=/, "", name)
    if (name == "valid") {
        seen_valid = 1
        in_valid = 1
    } else if (name == "refusals") {
        in_valid = 0
    }
    next
}

$1 == "ROW" {
    if (!in_valid)
        next
    doc = $2
    sub(/^doc=/, "", doc)
    arm = $3
    sub(/^arm=/, "", arm)
    if (arm != "walk-flat" && arm != "walk-zig")
        next
    med = bytes = count = status = ""
    for (i = 2; i <= NF; i++) {
        if ($i ~ /^median_ns=/)
            med = substr($i, 11)
        else if ($i ~ /^bytes=/)
            bytes = substr($i, 7)
        else if ($i ~ /^count=/)
            count = substr($i, 7)
        else if ($i ~ /^status=/)
            status = substr($i, 8)
    }
    if (med == "" || med + 0 <= 0)
        err("ROW " doc " arm=" arm " lacks a positive median_ns")
    if (bytes == "" || count == "")
        err("ROW " doc " arm=" arm " lacks bytes or count")
    key = doc SUBSEP arm
    if (key in med_of)
        err("duplicate ROW for " doc " arm=" arm)
    if (!(doc in seen)) {
        seen[doc] = 1
        order[++ndoc] = doc
    }
    med_of[key] = med + 0
    bytes_of[key] = bytes + 0
    count_of[key] = count + 0
    status_of[key] = status
}

END {
    if (!seen_valid)
        err("no SECTION name=valid in the timings file")
    if (ndoc == 0)
        err("no walk-flat/walk-zig ROW rows in the valid section")

    for (i = 1; i <= ndoc; i++) {
        d = order[i]
        fk = d SUBSEP "walk-flat"
        zk = d SUBSEP "walk-zig"
        if (!(fk in med_of) || !(zk in med_of))
            err("document " d " does not carry both walk-flat and walk-zig rows")
        if (bytes_of[fk] != bytes_of[zk] || count_of[fk] != count_of[zk] ||
            status_of[fk] != status_of[zk])
            err("arms disagree on bytes/count/status for " d)
        for (a = 1; a <= narms; a++) {
            arm = armname[a]
            key = d SUBSEP arm
            m = med_of[key]
            doc_s = 1e9 / m
            mib_s = (bytes_of[key] / 1048576) * 1e9 / m
            mword_s = (count_of[key] / 1e6) * 1e9 / m
            printf "DOC\t%s\tarm=%s\tmedian_ns=%d\tbytes=%d\tcount=%d\tdoc_s=%.6f\tmib_s=%.6f\tmword_s=%.6f\n", \
                d, arm, m, bytes_of[key], count_of[key], doc_s, mib_s, mword_s
            sum_med[arm] += m
            sum_bytes[arm] += bytes_of[key]
            sum_count[arm] += count_of[key]
        }
    }

    for (a = 1; a <= narms; a++) {
        arm = armname[a]
        m = sum_med[arm]
        doc_s = ndoc * 1e9 / m
        mib_s = (sum_bytes[arm] / 1048576) * 1e9 / m
        mword_s = (sum_count[arm] / 1e6) * 1e9 / m
        printf "AGG\t%s\tarm=%s\tdocs=%d\tsum_median_ns=%d\tsum_bytes=%d\tsum_count=%d\tdoc_s=%.6f\tmib_s=%.6f\tmword_s=%.6f\n", \
            mode, arm, ndoc, m, sum_bytes[arm], sum_count[arm], doc_s, mib_s, mword_s
    }
}

function err(message) {
    print "rate: " message > "/dev/stderr"
    exit 2
}
