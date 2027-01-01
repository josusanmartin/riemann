import type { Metadata } from "next";
import Link from "next/link";
import styles from "../../(public)/challenges/challenges.module.css";

export const metadata: Metadata = {
  title: "Privacy and data use",
  description: "What happens to your account details, Lean source and verification history, and how to make a private request.",
};

const contact = "soft.hope2834@fastmail.com";

export default function PrivacyPage() {
  return <main id="main-content" className={`shell section-space ${styles.directory}`}>
    <h1>Privacy and data use</h1>
    <p>You can read the leaderboards without signing in. We use cookieless Cloudflare Web Analytics on public pages. If you submit a proof, we use your GitHub handle to credit your work. An accepted proof becomes public.</p>

    <section id="requests"><h2>Contact and privacy requests</h2>
      <p>Email the project operator at <a className="text-link" href={`mailto:${contact}`}>{contact}</a>. You can write in English or Spanish, including if you have lost access to GitHub or someone else named you in a proof. Include the record link or account handle if you have it. Please keep personal details out of public GitHub issues.</p>
      <p>You may request access and a copy, correction, deletion, restriction, or object to processing. Where applicable, you can request a portable copy or withdraw consent. Describe the data and what you want done. We may ask for information needed to verify your connection to that data. Your <Link className="text-link" href="/dashboard">dashboard</Link> shows your own submission history.</p>
      <p>For GDPR requests, we normally respond within one month of receipt. If an extension is necessary, we will explain why within that month. You can also contact the <a className="text-link" href="https://www.edpb.europa.eu/about-edpb/about-edpb/members_en">data protection authority</a> where you live or work or where you believe an infringement occurred.</p>
      <p lang="es">Para ejercer tus derechos de acceso, rectificación, cancelación u oposición (ARCO), escribe al correo anterior. Indica a qué datos se refiere tu solicitud y qué necesitas. Puedes usar este canal sin iniciar sesión.</p>
    </section>

    <section><h2>When you browse or sign in</h2>
      <p><a className="text-link" href="https://developers.cloudflare.com/web-analytics/">Cloudflare Web Analytics</a> measures visits, page views, public page paths, referring sites, browser and device type, country and page performance. Your browser contacts Cloudflare directly. Cloudflare receives the connection IP address and uses it to determine the country. The analytics service does not use cookies or persistent visitor IDs. Visits can include repeat readers.</p>
      <p>We exclude account, sign-in, submission form, admin and privacy pages. We skip the analytics script when your browser signals Do Not Track, Global Privacy Control or reduced data usage. We do not send proof text, account details or search queries as analytics events.</p>
      <p>Vercel serves the site and receives connection information such as IP addresses, requested paths and request times. For submission and status requests, the app uses a keyed digest of the IP address for one-minute rate limits. It clears expired counters when traffic resumes. The hosting provider still receives the IP address.</p>
      <p>GitHub handles sign-in. The app uses your numeric GitHub ID and login to identify your account, enforce submission limits and show your history. It requests the profile permission and discards profile names, email and avatar fields. You can revoke the app in <a className="text-link" href="https://github.com/settings/applications">GitHub’s authorized applications</a>.</p>
      <p>Sign-in uses cookies for the session, callback and security checks. The browser session expires after 30 days of inactivity. The submission page stores a job handle and digest in your browser so it can reconnect. Clearing this site’s browser data removes those local copies. A CLI session lasts 24 hours. Running <code>riemann logout</code> removes its saved credential from your device.</p>
    </section>

    <section><h2>When you submit a proof</h2>
      <p>You supply the source, claimed score, method and summary. Each submission uses your handle for public credit unless you choose a full name or pseudonym. For a published submission linked to your GitHub account ID, open <Link className="text-link" href="/dashboard">My submissions</Link> and choose Edit name &amp; details. We store name changes separately in encrypted form and show your selected credit publicly. The original source, submission manifest, verification receipt and GitHub login remain unchanged. For older entries, email the privacy contact with the record link and the credit you want. Model and harness credits are optional. The verifier sends the source and submission manifest to an isolated Cubicle worker for verification. Boat is the fallback provider. The site requests deletion of each Cubicle worker after recording its result and retries cleanup of abandoned workers. Verification produces job IDs, digests, timestamps, results and diagnostic output. Keep private email addresses, secrets and other personal details out of the source and comments.</p>
      <p>For ZIP uploads, the server encrypts each part separately and stages it as an unlisted GitHub object. The client holds the part receipts, which expire after 30 minutes. GitHub may retain encrypted parts after expiry. We strip ZIP metadata and preserve Lean file paths and contents. An accepted project publishes all submitted source files.</p>
      <p>GitHub hosts the queue and archive. Every admitted upload, including a failed one, enters the encrypted archive. Authorized maintainers can recover it for verification, troubleshooting or a replay. The public automation branch contains encrypted files and queue metadata, including pseudonymous account keys, job identifiers, digests and status information. Your account dashboard can show retained logs for your own attempts.</p>
      <p>If a proof sets a record, the site and public GitHub repository publish the source under Apache-2.0, its attribution, method, score and verification evidence. Copies can be downloaded, forked or cited worldwide. Earlier research entries also use author and result information from the linked publications and repositories.</p>
    </section>

    <section><h2>Purposes and retention</h2>
      <p>We use account and submission data to provide the verification and publication you request. We process operational data for the project’s interests in preventing abuse, investigating failures and keeping scientific records reproducible. You can ask us to review a verdict or object to a use of your personal data. The publication checkbox authorizes licensing and publication of your proof.</p>
      <p>Public records are intended to remain available for citation. The current encrypted submission archive and retained verifier logs have no automatic expiry. Git history can retain earlier versions. If you request removal or correction, we will assess the personal data, explain what we can change, and tell you about any copies or retention requirements that affect your request.</p>
      <p>Last updated 1 January 2027.</p>
      <p>Hosting, sign-in, repository storage, verification and the privacy inbox involve Vercel, GitHub, Cloudflare, Cubicle, Boat and Fastmail. Data may be processed outside your country, including outside the European Economic Area. You can ask about processing locations and applicable transfer safeguards using the private email above. We publish changes to these practices on this page and update its date.</p>
    </section>
  </main>;
}
