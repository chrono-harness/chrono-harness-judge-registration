"""Read the landed host with the workflow's installed report reader."""
import os
import sys

reader = os.environ.get("REPORT_READER", "chrono-ci")
os.execvp(reader, [reader, "landed-report", *sys.argv[1:], "--runner", ".chrono-harness/bin/chrono-harness", "--upload-prefix", "host"])
